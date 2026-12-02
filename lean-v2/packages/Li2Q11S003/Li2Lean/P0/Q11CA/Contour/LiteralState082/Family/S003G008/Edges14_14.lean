/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G008.Coordinates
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
def q11EdgeS003G008082E0U : Rat := ((48097935662672689 : Rat) / 20200162032805000)
def q11EdgeS003G008082E0LogArgument : Rat := ((2334404809335255292729522746490721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082E0AtanArgument : Rat := ((48097935662672689 : Rat) / 4581854900000000)
theorem q11EdgeS003G008082E0U_exact : q11EdgeS003G008082X = q11EdgeS003G008082E0U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082E0U = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48097935662672689 : Int) * 20200162032805000 = (48097935662672689 : Int) * 20200162032805000 := rfl
  have hBridge6 : q11EdgeS003G008082X = q11EdgeS003G008082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G008082E0LogArgument_exact : q11EdgeS003G008082E0U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082E0LogArgument := by
  have hBridge1 : q11EdgeS003G008082E0U = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48097935662672689 : Int) * (48097935662672689 : Int) * (408046546151576629896168025000000 : Int) = (2313411415010601282729522746490721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082E0U * q11EdgeS003G008082E0U) = N3.frac (2313411415010601282729522746490721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0U ^ 2) = (q11EdgeS003G008082E0U * q11EdgeS003G008082E0U) := pow_two q11EdgeS003G008082E0U
  have hBridge8 : (q11EdgeS003G008082E0U ^ 2) = N3.frac (2313411415010601282729522746490721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt10 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916370980000 : Int) * (916370980000 : Int) * (16321861846063065195846721 : Int) = (839735772986160400000000 : Int) * 4040032406561 * 4040032406561 := rfl
  have hBridge14 : (q11EdgeS003G008082Y * q11EdgeS003G008082Y) = N3.frac (839735772986160400000000) (16321861846063065195846721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G008082Y ^ 2) = (q11EdgeS003G008082Y * q11EdgeS003G008082Y) := pow_two q11EdgeS003G008082Y
  have hBridge16 : (q11EdgeS003G008082Y ^ 2) = N3.frac (839735772986160400000000) (16321861846063065195846721) := hBridge15.trans hBridge14
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2313411415010601282729522746490721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (2334404809335255292729522746490721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082E0U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (2334404809335255292729522746490721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082E0LogArgument = N3.frac (2334404809335255292729522746490721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2334404809335255292729522746490721 : Int) * 408046546151576629896168025000000 = (2334404809335255292729522746490721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082E0U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082E0AtanArgument_exact : q11EdgeS003G008082E0U / q11EdgeS003G008082Y = q11EdgeS003G008082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G008082E0U = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48097935662672689 : Int) * 4040032406561 * (4581854900000000 : Int) = (48097935662672689 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082E0U / q11EdgeS003G008082Y) = N3.frac (48097935662672689) (4581854900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082E0AtanArgument = N3.frac (48097935662672689) (4581854900000000) := rfl
  have hInt10 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48097935662672689 : Int) * 4581854900000000 = (48097935662672689 : Int) * 4581854900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082E0U / q11EdgeS003G008082Y) = q11EdgeS003G008082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082E0LogK : Int := 3
def q11EdgeS003G008082E0LogDown : Rat := ((98284790363 : Rat) / 137438953472)
def q11EdgeS003G008082E0LogUp : Rat := ((786278322905 : Rat) / 1099511627776)
def q11EdgeS003G008082E0LogY : Rat := ((-39154163109 : Rat) / 235723743835)
theorem q11EdgeS003G008082E0LogK_exact : logRed q11EdgeS003G008082E0LogArgument = q11EdgeS003G008082E0LogK := by
  have hBridge1 : q11EdgeS003G008082E0LogArgument = N3.frac (2334404809335255292729522746490721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-148894872382088614381794242260319 : Int) * 2334404809335255292729522746490721 + (851816807303623689939020454630728 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082E0LogArgument.num = (2334404809335255292729522746490721 : Int) ∧ q11EdgeS003G008082E0LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (-148894872382088614381794242260319) (851816807303623689939020454630728) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 2334404809335255292729522746490721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2334404809335255292729522746490721 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2334404809335255292729522746490721 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 408046546151576629896168025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (408046546151576629896168025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 408046546151576629896168025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1632186184606306519584672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2334404809335255292729522746490721 : Int) * 1 * (1632186184606306519584672100000000 : Int) = (2334404809335255292729522746490721 : Int) * 408046546151576629896168025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082E0LogArgument / pow2z (2 : Int)) = N3.frac (2334404809335255292729522746490721) (1632186184606306519584672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1632186184606306519584672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632186184606306519584672099999999 rfl
  have hInt41 : (4 : Int) * 1632186184606306519584672100000000 < (2334404809335255292729522746490721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474469689580539799849879839472162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G008082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (110 : Int) - 108 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G008082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2334404809335255292729522746490721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G008082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G008082E0LogDown_exact : rdn (q11EdgeS003G008082E0LogArgument / pow2z q11EdgeS003G008082E0LogK) = q11EdgeS003G008082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G008082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E0LogArgument = N3.frac (2334404809335255292729522746490721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3264372369212613039169344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2334404809335255292729522746490721 : Int) * 1 * (3264372369212613039169344200000000 : Int) = (2334404809335255292729522746490721 : Int) * 408046546151576629896168025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E0LogArgument / pow2z q11EdgeS003G008082E0LogK) = N3.frac (2334404809335255292729522746490721) (3264372369212613039169344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3264372369212613039169344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (786278322904 : Int) * 3264372369212613039169344200000000 ≤ (2334404809335255292729522746490721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1679003971962514260111281589866496 rfl
  have hInt18 : (2334404809335255292729522746490721 : Int) * 1099511627776 < ((786278322904 : Int)+1) * 3264372369212613039169344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1585368397250098779058062610133503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082E0LogArgument / pow2z q11EdgeS003G008082E0LogK)) = N3.frac (786278322904) 1099511627776 := root129_rdn_cert (786278322904 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082E0LogDown = N3.frac (98284790363) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786278322904 : Int) * 137438953472 = (98284790363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082E0LogArgument / pow2z q11EdgeS003G008082E0LogK)) = q11EdgeS003G008082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082E0LogUp_exact : rup (q11EdgeS003G008082E0LogArgument / pow2z q11EdgeS003G008082E0LogK) = q11EdgeS003G008082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G008082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E0LogArgument = N3.frac (2334404809335255292729522746490721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3264372369212613039169344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2334404809335255292729522746490721 : Int) * 1 * (3264372369212613039169344200000000 : Int) = (2334404809335255292729522746490721 : Int) * 408046546151576629896168025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E0LogArgument / pow2z q11EdgeS003G008082E0LogK) = N3.frac (2334404809335255292729522746490721) (3264372369212613039169344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3264372369212613039169344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((786278322905 : Int)-1) * 3264372369212613039169344200000000 < (2334404809335255292729522746490721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1679003971962514260111281589866495 rfl
  have hInt18 : (2334404809335255292729522746490721 : Int) * 1099511627776 ≤ (786278322905 : Int) * 3264372369212613039169344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1585368397250098779058062610133504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082E0LogArgument / pow2z q11EdgeS003G008082E0LogK)) = N3.frac (786278322905) 1099511627776 := root129_rup_cert (786278322905 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082E0LogUp = N3.frac (786278322905) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786278322905 : Int) * 1099511627776 = (786278322905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082E0LogArgument / pow2z q11EdgeS003G008082E0LogK)) = q11EdgeS003G008082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082E0LogY_exact : logCoordinate q11EdgeS003G008082E0LogDown = q11EdgeS003G008082E0LogY := by
  have hBridge1 : q11EdgeS003G008082E0LogDown = N3.frac (98284790363) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((98284790363 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-39154163109 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082E0LogDown - (1 : Rat)) = N3.frac (-39154163109) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((98284790363 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (235723743835 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082E0LogDown + (1 : Rat)) = N3.frac (235723743835) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-39154163109 : Int) * 137438953472 * (235723743835 : Int) = (-39154163109 : Int) * 137438953472 * (235723743835 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082E0LogDown - (1 : Rat)) / (q11EdgeS003G008082E0LogDown + (1 : Rat))) = N3.frac (-39154163109) (235723743835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082E0LogDown = ((q11EdgeS003G008082E0LogDown - (1 : Rat)) / (q11EdgeS003G008082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082E0LogDown = N3.frac (-39154163109) (235723743835) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt23 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-39154163109 : Int) * 235723743835 = (-39154163109 : Int) * 235723743835 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082E0LogDown = q11EdgeS003G008082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082E0LogH0 : Rat := ((41168651292492664130371659903074937177697477744614154033312368796586628242809298985938707769719865788001598854252732 : Rat) / 40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125)
def q11EdgeS003G008082E0LogH1 : Rat := ((746431890773311904818956741768748906741079654586112827428851197126309884199499498236455921741 : Rat) / 2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375)
def q11EdgeS003G008082E0LogH2 : Rat := ((2695257420684109320662049418834541190643907792913286953492278196793312 : Rat) / 13210239932479919073959590524328880191779395505549131413760525200203125)
def q11EdgeS003G008082E0LogH3 : Rat := ((34708252594769107383579288109828395711869641927 : Rat) / 237740978286533122913924404339913486865344448125)
def q11EdgeS003G008082E0LogH4 : Rat := ((625019953882371294492404 : Rat) / 5501002657351281350215275)
def q11EdgeS003G008082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082E0LogP1 : Rat := ((1533048488766176545881 : Rat) / 55565683407588700507225)
def q11EdgeS003G008082E0LogP2 : Rat := ((2350237668908257734994885855314140098066161 : Rat) / 3087545172552378219661355900518356972277200625)
def q11EdgeS003G008082E0LogP3 : Rat := ((3603028306561146110511756667898011544184952033528617842790032841 : Rat) / 171561557564674273687786889926349093399732409162975732646240587015625)
def q11EdgeS003G008082E0LogP4 : Rat := ((5523617100355321306899617162217420365070954429065462449085704867318327250051933277921 : Rat) / 9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625)
def q11EdgeS003G008082E0LogP5 : Rat := ((8467972848222735463016107075014538428481445094231960346532951279330998387157459608925260450191789780793401 : Rat) / 529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625)
def q11EdgeS003G008082E0LogP6 : Rat := ((12981812977880880276266211797784026856803260748758775884926292935858029134108866404147426191401851763875419381661250133858531281 : Rat) / 29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625)
theorem q11EdgeS003G008082E0LogH6_exact : hsum (q11EdgeS003G008082E0LogY ^ 2) 6 0 = q11EdgeS003G008082E0LogH6 := by
  have hBridge1 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt2 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge6 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge8 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082E0LogH5_exact : hsum (q11EdgeS003G008082E0LogY ^ 2) 5 1 = q11EdgeS003G008082E0LogH5 := by
  have hBridge1 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt2 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge6 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge8 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533048488766176545881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55565683407588700507225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH6)) = q11EdgeS003G008082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 5 0 q11EdgeS003G008082E0LogH6 q11EdgeS003G008082E0LogH5 q11EdgeS003G008082E0LogH6_exact hBridge32
theorem q11EdgeS003G008082E0LogH4_exact : hsum (q11EdgeS003G008082E0LogY ^ 2) 4 2 = q11EdgeS003G008082E0LogH4 := by
  have hBridge1 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt2 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge6 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge8 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E0LogH4 = N3.frac (625019953882371294492404) (5501002657351281350215275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (611222517483475705579475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533048488766176545881 : Int) * (1 : Int) * (611222517483475705579475 : Int) = (1533048488766176545881 : Int) * 55565683407588700507225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH5) = N3.frac (1533048488766176545881) (611222517483475705579475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (611222517483475705579475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5501002657351281350215275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 611222517483475705579475 + (1533048488766176545881 : Int) * 9) * (5501002657351281350215275 : Int) = (625019953882371294492404 : Int) * 9 * 611222517483475705579475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH5)) = N3.frac (625019953882371294492404) (5501002657351281350215275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5501002657351281350215275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5501002657351281350215275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (625019953882371294492404 : Int) * 5501002657351281350215275 = (625019953882371294492404 : Int) * 5501002657351281350215275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH5)) = q11EdgeS003G008082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 4 1 q11EdgeS003G008082E0LogH5 q11EdgeS003G008082E0LogH4 q11EdgeS003G008082E0LogH5_exact hBridge32
theorem q11EdgeS003G008082E0LogH3_exact : hsum (q11EdgeS003G008082E0LogY ^ 2) 3 3 = q11EdgeS003G008082E0LogH3 := by
  have hBridge1 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt2 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge6 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge8 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E0LogH3 = N3.frac (34708252594769107383579288109828395711869641927) (237740978286533122913924404339913486865344448125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E0LogH4 = N3.frac (625019953882371294492404) (5501002657351281350215275) := rfl
  have hInt19 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5501002657351281350215275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33962996898076160416274914905701926695049206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533048488766176545881 : Int) * (625019953882371294492404 : Int) * (33962996898076160416274914905701926695049206875 : Int) = (106465099527563852472053314875209859545776436 : Int) * 55565683407588700507225 * 5501002657351281350215275 := rfl
  have hBridge23 : ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH4) = N3.frac (106465099527563852472053314875209859545776436) (33962996898076160416274914905701926695049206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33962996898076160416274914905701926695049206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237740978286533122913924404339913486865344448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33962996898076160416274914905701926695049206875 + (106465099527563852472053314875209859545776436 : Int) * 7) * (237740978286533122913924404339913486865344448125 : Int) = (34708252594769107383579288109828395711869641927 : Int) * 7 * 33962996898076160416274914905701926695049206875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH4)) = N3.frac (34708252594769107383579288109828395711869641927) (237740978286533122913924404339913486865344448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237740978286533122913924404339913486865344448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237740978286533122913924404339913486865344448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34708252594769107383579288109828395711869641927 : Int) * 237740978286533122913924404339913486865344448125 = (34708252594769107383579288109828395711869641927 : Int) * 237740978286533122913924404339913486865344448125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH4)) = q11EdgeS003G008082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 3 2 q11EdgeS003G008082E0LogH4 q11EdgeS003G008082E0LogH3 q11EdgeS003G008082E0LogH4_exact hBridge32
theorem q11EdgeS003G008082E0LogH2_exact : hsum (q11EdgeS003G008082E0LogY ^ 2) 2 4 = q11EdgeS003G008082E0LogH2 := by
  have hBridge1 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt2 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge6 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge8 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E0LogH2 = N3.frac (2695257420684109320662049418834541190643907792913286953492278196793312) (13210239932479919073959590524328880191779395505549131413760525200203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E0LogH3 = N3.frac (34708252594769107383579288109828395711869641927) (237740978286533122913924404339913486865344448125) := rfl
  have hInt19 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (237740978286533122913924404339913486865344448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13210239932479919073959590524328880191779395505549131413760525200203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533048488766176545881 : Int) * (34708252594769107383579288109828395711869641927 : Int) * (13210239932479919073959590524328880191779395505549131413760525200203125 : Int) = (53209434188125505870131313968765152288028691803460670740173156752687 : Int) * 55565683407588700507225 * 237740978286533122913924404339913486865344448125 := rfl
  have hBridge23 : ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH3) = N3.frac (53209434188125505870131313968765152288028691803460670740173156752687) (13210239932479919073959590524328880191779395505549131413760525200203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13210239932479919073959590524328880191779395505549131413760525200203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13210239932479919073959590524328880191779395505549131413760525200203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13210239932479919073959590524328880191779395505549131413760525200203125 + (53209434188125505870131313968765152288028691803460670740173156752687 : Int) * 5) * (13210239932479919073959590524328880191779395505549131413760525200203125 : Int) = (2695257420684109320662049418834541190643907792913286953492278196793312 : Int) * 5 * 13210239932479919073959590524328880191779395505549131413760525200203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH3)) = N3.frac (2695257420684109320662049418834541190643907792913286953492278196793312) (13210239932479919073959590524328880191779395505549131413760525200203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13210239932479919073959590524328880191779395505549131413760525200203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13210239932479919073959590524328880191779395505549131413760525200203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2695257420684109320662049418834541190643907792913286953492278196793312 : Int) * 13210239932479919073959590524328880191779395505549131413760525200203125 = (2695257420684109320662049418834541190643907792913286953492278196793312 : Int) * 13210239932479919073959590524328880191779395505549131413760525200203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH3)) = q11EdgeS003G008082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 2 3 q11EdgeS003G008082E0LogH3 q11EdgeS003G008082E0LogH2 q11EdgeS003G008082E0LogH3_exact hBridge32
theorem q11EdgeS003G008082E0LogH1_exact : hsum (q11EdgeS003G008082E0LogY ^ 2) 1 5 = q11EdgeS003G008082E0LogH1 := by
  have hBridge1 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt2 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge6 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge8 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E0LogH1 = N3.frac (746431890773311904818956741768748906741079654586112827428851197126309884199499498236455921741) (2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E0LogH2 = N3.frac (2695257420684109320662049418834541190643907792913286953492278196793312) (13210239932479919073959590524328880191779395505549131413760525200203125) := rfl
  have hInt19 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13210239932479919073959590524328880191779395505549131413760525200203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (734036009826465114597434103097182651114073050118798533230276325553971138372088849360530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533048488766176545881 : Int) * (2695257420684109320662049418834541190643907792913286953492278196793312 : Int) * (734036009826465114597434103097182651114073050118798533230276325553971138372088849360530078125 : Int) = (4131960315615596740507546223855418542335534822438098066191623857446248609136882958641947872 : Int) * 55565683407588700507225 * 13210239932479919073959590524328880191779395505549131413760525200203125 := rfl
  have hBridge23 : ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH2) = N3.frac (4131960315615596740507546223855418542335534822438098066191623857446248609136882958641947872) (734036009826465114597434103097182651114073050118798533230276325553971138372088849360530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (734036009826465114597434103097182651114073050118798533230276325553971138372088849360530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 734036009826465114597434103097182651114073050118798533230276325553971138372088849360530078125 + (4131960315615596740507546223855418542335534822438098066191623857446248609136882958641947872 : Int) * 3) * (2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375 : Int) = (746431890773311904818956741768748906741079654586112827428851197126309884199499498236455921741 : Int) * 3 * 734036009826465114597434103097182651114073050118798533230276325553971138372088849360530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH2)) = N3.frac (746431890773311904818956741768748906741079654586112827428851197126309884199499498236455921741) (2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (746431890773311904818956741768748906741079654586112827428851197126309884199499498236455921741 : Int) * 2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375 = (746431890773311904818956741768748906741079654586112827428851197126309884199499498236455921741 : Int) * 2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH2)) = q11EdgeS003G008082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 1 4 q11EdgeS003G008082E0LogH2 q11EdgeS003G008082E0LogH1 q11EdgeS003G008082E0LogH2_exact hBridge32
theorem q11EdgeS003G008082E0LogH0_exact : hsum (q11EdgeS003G008082E0LogY ^ 2) 0 6 = q11EdgeS003G008082E0LogH0 := by
  have hBridge1 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt2 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge6 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge8 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E0LogH0 = N3.frac (41168651292492664130371659903074937177697477744614154033312368796586628242809298985938707769719865788001598854252732) (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E0LogH1 = N3.frac (746431890773311904818956741768748906741079654586112827428851197126309884199499498236455921741) (2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375) := rfl
  have hInt19 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533048488766176545881 : Int) * (746431890773311904818956741768748906741079654586112827428851197126309884199499498236455921741 : Int) * (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 : Int) = (381438760705635191414407178639610624063134429262825980682225920707154385829888578823919680523828942239542477299607 : Int) * 55565683407588700507225 * 2202108029479395343792302309291547953342219150356395599690828976661913415116266548081590234375 := rfl
  have hBridge23 : ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH1) = N3.frac (381438760705635191414407178639610624063134429262825980682225920707154385829888578823919680523828942239542477299607) (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 + (381438760705635191414407178639610624063134429262825980682225920707154385829888578823919680523828942239542477299607 : Int) * 1) * (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 : Int) = (41168651292492664130371659903074937177697477744614154033312368796586628242809298985938707769719865788001598854252732 : Int) * 1 * 40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH1)) = N3.frac (41168651292492664130371659903074937177697477744614154033312368796586628242809298985938707769719865788001598854252732) (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41168651292492664130371659903074937177697477744614154033312368796586628242809298985938707769719865788001598854252732 : Int) * 40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 = (41168651292492664130371659903074937177697477744614154033312368796586628242809298985938707769719865788001598854252732 : Int) * 40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082E0LogY ^ 2) * q11EdgeS003G008082E0LogH1)) = q11EdgeS003G008082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 0 5 q11EdgeS003G008082E0LogH1 q11EdgeS003G008082E0LogH0 q11EdgeS003G008082E0LogH1_exact hBridge32
theorem q11EdgeS003G008082E0LogP0_exact : (q11EdgeS003G008082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082E0LogP0 := by
  have hBridge1 : q11EdgeS003G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082E0LogP1_exact : (q11EdgeS003G008082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082E0LogP1 := by
  have hBridge1 : q11EdgeS003G008082E0LogP1 = N3.frac (1533048488766176545881) (55565683407588700507225) := rfl
  have hBridge2 : q11EdgeS003G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt4 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge8 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge10 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1533048488766176545881 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 1 * 55565683407588700507225 := rfl
  have hBridge15 : (q11EdgeS003G008082E0LogP0 * (q11EdgeS003G008082E0LogY ^ 2)) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1533048488766176545881 : Int) * 55565683407588700507225 = (1533048488766176545881 : Int) * 55565683407588700507225 := rfl
  have hBridge19 : (q11EdgeS003G008082E0LogP0 * (q11EdgeS003G008082E0LogY ^ 2)) = q11EdgeS003G008082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 0 q11EdgeS003G008082E0LogP0 q11EdgeS003G008082E0LogP1 q11EdgeS003G008082E0LogP0_exact hBridge19
theorem q11EdgeS003G008082E0LogP2_exact : (q11EdgeS003G008082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082E0LogP2 := by
  have hBridge1 : q11EdgeS003G008082E0LogP2 = N3.frac (2350237668908257734994885855314140098066161) (3087545172552378219661355900518356972277200625) := rfl
  have hBridge2 : q11EdgeS003G008082E0LogP1 = N3.frac (1533048488766176545881) (55565683407588700507225) := rfl
  have hBridge3 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt4 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge8 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge10 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge9.trans hBridge8
  have hInt11 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3087545172552378219661355900518356972277200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1533048488766176545881 : Int) * (1533048488766176545881 : Int) * (3087545172552378219661355900518356972277200625 : Int) = (2350237668908257734994885855314140098066161 : Int) * 55565683407588700507225 * 55565683407588700507225 := rfl
  have hBridge15 : (q11EdgeS003G008082E0LogP1 * (q11EdgeS003G008082E0LogY ^ 2)) = N3.frac (2350237668908257734994885855314140098066161) (3087545172552378219661355900518356972277200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3087545172552378219661355900518356972277200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3087545172552378219661355900518356972277200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2350237668908257734994885855314140098066161 : Int) * 3087545172552378219661355900518356972277200625 = (2350237668908257734994885855314140098066161 : Int) * 3087545172552378219661355900518356972277200625 := rfl
  have hBridge19 : (q11EdgeS003G008082E0LogP1 * (q11EdgeS003G008082E0LogY ^ 2)) = q11EdgeS003G008082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 1 q11EdgeS003G008082E0LogP1 q11EdgeS003G008082E0LogP2 q11EdgeS003G008082E0LogP1_exact hBridge19
theorem q11EdgeS003G008082E0LogP3_exact : (q11EdgeS003G008082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082E0LogP3 := by
  have hBridge1 : q11EdgeS003G008082E0LogP3 = N3.frac (3603028306561146110511756667898011544184952033528617842790032841) (171561557564674273687786889926349093399732409162975732646240587015625) := rfl
  have hBridge2 : q11EdgeS003G008082E0LogP2 = N3.frac (2350237668908257734994885855314140098066161) (3087545172552378219661355900518356972277200625) := rfl
  have hBridge3 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt4 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge8 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge10 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge9.trans hBridge8
  have hInt11 : (3087545172552378219661355900518356972277200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171561557564674273687786889926349093399732409162975732646240587015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2350237668908257734994885855314140098066161 : Int) * (1533048488766176545881 : Int) * (171561557564674273687786889926349093399732409162975732646240587015625 : Int) = (3603028306561146110511756667898011544184952033528617842790032841 : Int) * 3087545172552378219661355900518356972277200625 * 55565683407588700507225 := rfl
  have hBridge15 : (q11EdgeS003G008082E0LogP2 * (q11EdgeS003G008082E0LogY ^ 2)) = N3.frac (3603028306561146110511756667898011544184952033528617842790032841) (171561557564674273687786889926349093399732409162975732646240587015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171561557564674273687786889926349093399732409162975732646240587015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171561557564674273687786889926349093399732409162975732646240587015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3603028306561146110511756667898011544184952033528617842790032841 : Int) * 171561557564674273687786889926349093399732409162975732646240587015625 = (3603028306561146110511756667898011544184952033528617842790032841 : Int) * 171561557564674273687786889926349093399732409162975732646240587015625 := rfl
  have hBridge19 : (q11EdgeS003G008082E0LogP2 * (q11EdgeS003G008082E0LogY ^ 2)) = q11EdgeS003G008082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 2 q11EdgeS003G008082E0LogP2 q11EdgeS003G008082E0LogP3 q11EdgeS003G008082E0LogP2_exact hBridge19
theorem q11EdgeS003G008082E0LogP4_exact : (q11EdgeS003G008082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082E0LogP4 := by
  have hBridge1 : q11EdgeS003G008082E0LogP4 = N3.frac (5523617100355321306899617162217420365070954429065462449085704867318327250051933277921) (9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625) := rfl
  have hBridge2 : q11EdgeS003G008082E0LogP3 = N3.frac (3603028306561146110511756667898011544184952033528617842790032841) (171561557564674273687786889926349093399732409162975732646240587015625) := rfl
  have hBridge3 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt4 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge8 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge10 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge9.trans hBridge8
  have hInt11 : (171561557564674273687786889926349093399732409162975732646240587015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3603028306561146110511756667898011544184952033528617842790032841 : Int) * (1533048488766176545881 : Int) * (9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625 : Int) = (5523617100355321306899617162217420365070954429065462449085704867318327250051933277921 : Int) * 171561557564674273687786889926349093399732409162975732646240587015625 * 55565683407588700507225 := rfl
  have hBridge15 : (q11EdgeS003G008082E0LogP3 * (q11EdgeS003G008082E0LogY ^ 2)) = N3.frac (5523617100355321306899617162217420365070954429065462449085704867318327250051933277921) (9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5523617100355321306899617162217420365070954429065462449085704867318327250051933277921 : Int) * 9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625 = (5523617100355321306899617162217420365070954429065462449085704867318327250051933277921 : Int) * 9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625 := rfl
  have hBridge19 : (q11EdgeS003G008082E0LogP3 * (q11EdgeS003G008082E0LogY ^ 2)) = q11EdgeS003G008082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 3 q11EdgeS003G008082E0LogP3 q11EdgeS003G008082E0LogP4 q11EdgeS003G008082E0LogP3_exact hBridge19
theorem q11EdgeS003G008082E0LogP5_exact : (q11EdgeS003G008082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082E0LogP5 := by
  have hBridge1 : q11EdgeS003G008082E0LogP5 = N3.frac (8467972848222735463016107075014538428481445094231960346532951279330998387157459608925260450191789780793401) (529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625) := rfl
  have hBridge2 : q11EdgeS003G008082E0LogP4 = N3.frac (5523617100355321306899617162217420365070954429065462449085704867318327250051933277921) (9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625) := rfl
  have hBridge3 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt4 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge8 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge10 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge9.trans hBridge8
  have hInt11 : (9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5523617100355321306899617162217420365070954429065462449085704867318327250051933277921 : Int) * (1533048488766176545881 : Int) * (529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625 : Int) = (8467972848222735463016107075014538428481445094231960346532951279330998387157459608925260450191789780793401 : Int) * 9532935192551494994771871468794579884598351300244136795198393838363261537299855186500390625 * 55565683407588700507225 := rfl
  have hBridge15 : (q11EdgeS003G008082E0LogP4 * (q11EdgeS003G008082E0LogY ^ 2)) = N3.frac (8467972848222735463016107075014538428481445094231960346532951279330998387157459608925260450191789780793401) (529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8467972848222735463016107075014538428481445094231960346532951279330998387157459608925260450191789780793401 : Int) * 529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625 = (8467972848222735463016107075014538428481445094231960346532951279330998387157459608925260450191789780793401 : Int) * 529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625 := rfl
  have hBridge19 : (q11EdgeS003G008082E0LogP4 * (q11EdgeS003G008082E0LogY ^ 2)) = q11EdgeS003G008082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 4 q11EdgeS003G008082E0LogP4 q11EdgeS003G008082E0LogP5 q11EdgeS003G008082E0LogP4_exact hBridge19
theorem q11EdgeS003G008082E0LogP6_exact : (q11EdgeS003G008082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082E0LogP6 := by
  have hBridge1 : q11EdgeS003G008082E0LogP6 = N3.frac (12981812977880880276266211797784026856803260748758775884926292935858029134108866404147426191401851763875419381661250133858531281) (29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625) := rfl
  have hBridge2 : q11EdgeS003G008082E0LogP5 = N3.frac (8467972848222735463016107075014538428481445094231960346532951279330998387157459608925260450191789780793401) (529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625) := rfl
  have hBridge3 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hInt4 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge8 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge10 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge9.trans hBridge8
  have hInt11 : (529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8467972848222735463016107075014538428481445094231960346532951279330998387157459608925260450191789780793401 : Int) * (1533048488766176545881 : Int) * (29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625 : Int) = (12981812977880880276266211797784026856803260748758775884926292935858029134108866404147426191401851763875419381661250133858531281 : Int) * 529704058854376999207237048369289955242004458640926338345846011375058102038693641650841403755792686308598134765625 * 55565683407588700507225 := rfl
  have hBridge15 : (q11EdgeS003G008082E0LogP5 * (q11EdgeS003G008082E0LogY ^ 2)) = N3.frac (12981812977880880276266211797784026856803260748758775884926292935858029134108866404147426191401851763875419381661250133858531281) (29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12981812977880880276266211797784026856803260748758775884926292935858029134108866404147426191401851763875419381661250133858531281 : Int) * 29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625 = (12981812977880880276266211797784026856803260748758775884926292935858029134108866404147426191401851763875419381661250133858531281 : Int) * 29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625 := rfl
  have hBridge19 : (q11EdgeS003G008082E0LogP5 * (q11EdgeS003G008082E0LogY ^ 2)) = q11EdgeS003G008082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0LogY ^ 2) 5 q11EdgeS003G008082E0LogP5 q11EdgeS003G008082E0LogP6 q11EdgeS003G008082E0LogP5_exact hBridge19
def q11EdgeS003G008082E0LogPositive : QI := ⟨((239711537465 : Rat) / 137438953472), ((958846150027 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082E0LogPositive_exact : logPos q11EdgeS003G008082E0LogArgument q11EdgeS003G008082E0LogK = q11EdgeS003G008082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082E0LogArgument q11EdgeS003G008082E0LogK q11EdgeS003G008082E0LogDown q11EdgeS003G008082E0LogUp q11EdgeS003G008082E0LogY q11EdgeS003G008082E0LogH0 q11EdgeS003G008082E0LogP6 q11EdgeS003G008082E0LogPositive
    q11EdgeS003G008082E0LogDown_exact q11EdgeS003G008082E0LogUp_exact q11EdgeS003G008082E0LogY_exact q11EdgeS003G008082E0LogH0_exact q11EdgeS003G008082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E0LogDown = N3.frac (98284790363) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G008082E0LogUp = N3.frac (786278322905) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082E0LogY = N3.frac (-39154163109) (235723743835) := rfl
  have hBridge7 : q11EdgeS003G008082E0LogH0 = N3.frac (41168651292492664130371659903074937177697477744614154033312368796586628242809298985938707769719865788001598854252732) (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125) := rfl
  have hBridge8 : q11EdgeS003G008082E0LogP6 = N3.frac (12981812977880880276266211797784026856803260748758775884926292935858029134108866404147426191401851763875419381661250133858531281) (29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (98284790363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98284790362 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (235723743835 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235723743834 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-39154163109 : Int) * 1 < (0 : Int) * 235723743835 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39154163108 rfl
  have hBridge16 : q11EdgeS003G008082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082E0LogY) = N3.frac (39154163109) (235723743835) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-39154163109) (235723743835))
  have hInt18 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-39154163109 : Int) * (41168651292492664130371659903074937177697477744614154033312368796586628242809298985938707769719865788001598854252732 : Int) * (9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 : Int) = (-1611924087683801438546525612636071220905495160670520033290362707408714884667301348877392461492297236301003416692198987036863788 : Int) * 235723743835 * 40787212531787028938957252724435326553634343315351328052630142875879473856979410407114788089196036845762056376953125 := rfl
  have hBridge22 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0) = N3.frac (-1611924087683801438546525612636071220905495160670520033290362707408714884667301348877392461492297236301003416692198987036863788) (9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1611924087683801438546525612636071220905495160670520033290362707408714884667301348877392461492297236301003416692198987036863788 : Int) * (9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 : Int) = (-3223848175367602877093051225272142441810990321341040066580725414817429769334602697754784922984594472602006833384397974073727576 : Int) * 1 * 9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) = N3.frac (-3223848175367602877093051225272142441810990321341040066580725414817429769334602697754784922984594472602006833384397974073727576) (9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6938143706651911364283662503203153185509445176350531596317068310366603549757324429414201596289486884668308444171196308881668285716882830428466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39154163109 : Int) * (12981812977880880276266211797784026856803260748758775884926292935858029134108866404147426191401851763875419381661250133858531281 : Int) * (6938143706651911364283662503203153185509445176350531596317068310366603549757324429414201596289486884668308444171196308881668285716882830428466796875 : Int) = (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629 : Int) * 235723743835 * 29433368034017044502298736804733785147628232672688203982160668411168260748480591980218587029678069870488693632839255931299587343994140625 := rfl
  have hBridge32 : ((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) = N3.frac (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629) (6938143706651911364283662503203153185509445176350531596317068310366603549757324429414201596289486884668308444171196308881668285716882830428466796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (235723743835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-39154163109 : Int) * (-39154163109 : Int) * (55565683407588700507225 : Int) = (1533048488766176545881 : Int) * 235723743835 * 235723743835 := rfl
  have hBridge37 : (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) = N3.frac (1533048488766176545881) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082E0LogY ^ 2) = (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogY) := pow_two q11EdgeS003G008082E0LogY
  have hBridge39 : (q11EdgeS003G008082E0LogY ^ 2) = N3.frac (1533048488766176545881) (55565683407588700507225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 55565683407588700507225 - (1533048488766176545881 : Int) * 1) * (55565683407588700507225 : Int) = (54032634918822523961344 : Int) * 1 * 55565683407588700507225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2)) = N3.frac (54032634918822523961344) (55565683407588700507225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6938143706651911364283662503203153185509445176350531596317068310366603549757324429414201596289486884668308444171196308881668285716882830428466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55565683407588700507225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6746721410154562341113184612474472754136519721986196839487993579856835279427277530357456677194373264369803741340077485634353459303442022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54032634918822523961344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629 : Int) * 55565683407588700507225 * (6746721410154562341113184612474472754136519721986196839487993579856835279427277530357456677194373264369803741340077485634353459303442022400000000000 : Int) = (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629 : Int) * 6938143706651911364283662503203153185509445176350531596317068310366603549757324429414201596289486884668308444171196308881668285716882830428466796875 * (54032634918822523961344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))) = N3.frac (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629) (6746721410154562341113184612474472754136519721986196839487993579856835279427277530357456677194373264369803741340077485634353459303442022400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6746721410154562341113184612474472754136519721986196839487993579856835279427277530357456677194373264369803741340077485634353459303442022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3373360705077281170556592306237236377068259860993098419743996789928417639713638765178728338597186632184901870670038742817176729651721011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629 : Int) * (3373360705077281170556592306237236377068259860993098419743996789928417639713638765178728338597186632184901870670038742817176729651721011200000000000 : Int) = (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629 : Int) * 1 * 6746721410154562341113184612474472754136519721986196839487993579856835279427277530357456677194373264369803741340077485634353459303442022400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2)))) = N3.frac (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629) (3373360705077281170556592306237236377068259860993098419743996789928417639713638765178728338597186632184901870670038742817176729651721011200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G008082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G008082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G008082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G008082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((786278322905 : Int) * 137438953472 - (98284790363 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G008082E0LogUp - q11EdgeS003G008082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (786278322904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (98284790363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (786278322904 : Int) = (1 : Int) * 1099511627776 * (98284790363 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082E0LogUp - q11EdgeS003G008082E0LogDown) / q11EdgeS003G008082E0LogDown) = N3.frac (1) (786278322904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3373360705077281170556592306237236377068259860993098419743996789928417639713638765178728338597186632184901870670038742817176729651721011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51949754858190130026571521516053440206851201859293715664057550564897631651590036983752416414396674135647488808318596639384521636636503572480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3223848175367602877093051225272142441810990321341040066580725414817429769334602697754784922984594472602006833384397974073727576 : Int) * 3373360705077281170556592306237236377068259860993098419743996789928417639713638765178728338597186632184901870670038742817176729651721011200000000000 - (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629 : Int) * 9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375) * (51949754858190130026571521516053440206851201859293715664057550564897631651590036983752416414396674135647488808318596639384521636636503572480000000000 : Int) = (-17419301157162679058386832240012222449151334481388129134310544605761059288712247044873438056207310533979476397191273798756709845071236204827552856701 : Int) * 9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 * 3373360705077281170556592306237236377068259860993098419743996789928417639713638765178728338597186632184901870670038742817176729651721011200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))))) = N3.frac (-17419301157162679058386832240012222449151334481388129134310544605761059288712247044873438056207310533979476397191273798756709845071236204827552856701) (51949754858190130026571521516053440206851201859293715664057550564897631651590036983752416414396674135647488808318596639384521636636503572480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51949754858190130026571521516053440206851201859293715664057550564897631651590036983752416414396674135647488808318596639384521636636503572480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17419301157162679058386832240012222449151334481388129134310544605761059288712247044873438056207310533979476397191273798756709845071236204827552856701 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 51949754858190130026571521516053440206851201859293715664057550564897631651590036983752416414396674135647488808318596639384521636636503572480000000000) * (2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 : Int) = (4424178573000085508373389029516857281144643398034681269708058932291040827416653583570208481834577555379484023647171682564593167746369248679034896027686448151 : Int) * 51949754858190130026571521516053440206851201859293715664057550564897631651590036983752416414396674135647488808318596639384521636636503572480000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))))) + ((q11EdgeS003G008082E0LogK : Rat) * L2.lo)) = N3.frac (4424178573000085508373389029516857281144643398034681269708058932291040827416653583570208481834577555379484023647171682564593167746369248679034896027686448151) (2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3373360705077281170556592306237236377068259860993098419743996789928417639713638765178728338597186632184901870670038742817176729651721011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3223848175367602877093051225272142441810990321341040066580725414817429769334602697754784922984594472602006833384397974073727576 : Int) * 3373360705077281170556592306237236377068259860993098419743996789928417639713638765178728338597186632184901870670038742817176729651721011200000000000 + (508292022786480995509428238235975912306111457679958580293579888053299747584172590551078639180686757327417524425344511125945017307452712629 : Int) * 9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375) * (259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000 : Int) = (-87096505707536423782816087891609163557416381911799481188839101663593993683353074096404611336170442236071621357534070232280494511960648358790046538639 : Int) * 9614514438586667404382491293230148761553475331926321076905237197273263295797193965676059368977955720527636382763726635302734375 * 3373360705077281170556592306237236377068259860993098419743996789928417639713638765178728338597186632184901870670038742817176729651721011200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))))) = N3.frac (-87096505707536423782816087891609163557416381911799481188839101663593993683353074096404611336170442236071621357534070232280494511960648358790046538639) (259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (786278322904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-87096505707536423782816087891609163557416381911799481188839101663593993683353074096404611336170442236071621357534070232280494511960648358790046538639 : Int) * 786278322904 + (1 : Int) * 259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000) * (259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000 : Int) = (-87096505707206071582170891595901547499980956030742784559192971313938765726125783166559442357521264463912303623417251719255294960010973453190046538639 : Int) * 259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000 * 786278322904 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))))) + ((q11EdgeS003G008082E0LogUp - q11EdgeS003G008082E0LogDown) / q11EdgeS003G008082E0LogDown)) = N3.frac (-87096505707206071582170891595901547499980956030742784559192971313938765726125783166559442357521264463912303623417251719255294960010973453190046538639) (259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-87096505707206071582170891595901547499980956030742784559192971313938765726125783166559442357521264463912303623417251719255294960010973453190046538639 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000) * (2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 : Int) = (4424178573767735153984155786616783225443220440993066647788747601653891769334586350330767196661619926089848912404545387511497138424787085793668544166510154729 : Int) * 259748774290950650132857607580267201034256009296468578320287752824488158257950184918762082071983370678237444041592983196922608183182517862400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))))) + ((q11EdgeS003G008082E0LogUp - q11EdgeS003G008082E0LogDown) / q11EdgeS003G008082E0LogDown)) + ((q11EdgeS003G008082E0LogK : Rat) * L2.hi)) = N3.frac (4424178573767735153984155786616783225443220440993066647788747601653891769334586350330767196661619926089848912404545387511497138424787085793668544166510154729) (2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1917692299720 : Int) * 2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 ≤ (4424178573000085508373389029516857281144643398034681269708058932291040827416653583570208481834577555379484023647171682564593167746369248679034896027686448151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1255675177828791487383069754963119383053664640941323294912563063887195153115232283833205052134894896056765347454430865731821511400693576108442969841835442176 rfl
  have hInt115 : (4424178573000085508373389029516857281144643398034681269708058932291040827416653583570208481834577555379484023647171682564593167746369248679034896027686448151 : Int) * 1099511627776 < ((1917692299720 : Int)+1) * 2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280933946106273455320617819062927502046491699844502665246497022289447017372562490764080905599317708222897192014250610800625834138198199891557030158164557823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))))) + ((q11EdgeS003G008082E0LogK : Rat) * L2.lo))) = N3.frac (1917692299720) 1099511627776 := root129_rdn_cert (1917692299720 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1917692300054 : Int)-1) * 2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 < (4424178573767735153984155786616783225443220440993066647788747601653891769334586350330767196661619926089848912404545387511497138424787085793668544166510154729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604548314615856377463487709071857708420588841476468084173254299306440166508831317640924450117421943466263953293827632611826565133801743127729411316414152703 rfl
  have hInt119 : (4424178573767735153984155786616783225443220440993066647788747601653891769334586350330767196661619926089848912404545387511497138424787085793668544166510154729 : Int) * 1099511627776 ≤ (1917692300054 : Int) * 2536609123935064942703687574026046885100156340785825960159060086176642170487794774597285957734212604279662539468681476532447345538891776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1932060809319208565240199864954189176679567499309357875985805786870202003978963456956361507616790660813398586174853843920620780405090032872270588683585847296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))))) + ((q11EdgeS003G008082E0LogUp - q11EdgeS003G008082E0LogDown) / q11EdgeS003G008082E0LogDown)) + ((q11EdgeS003G008082E0LogK : Rat) * L2.hi))) = N3.frac (1917692300054) 1099511627776 := root129_rup_cert (1917692300054 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082E0LogPositive.lo = N3.frac (239711537465) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G008082E0LogPositive.hi = N3.frac (958846150027) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1917692299720 : Int) * 137438953472 = (239711537465 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))))) + ((q11EdgeS003G008082E0LogK : Rat) * L2.lo))) = q11EdgeS003G008082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1917692300054 : Int) * 549755813888 = (958846150027 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082E0LogY * q11EdgeS003G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E0LogY) * q11EdgeS003G008082E0LogP6) / ((1 : Rat) - (q11EdgeS003G008082E0LogY ^ 2))))) + ((q11EdgeS003G008082E0LogUp - q11EdgeS003G008082E0LogDown) / q11EdgeS003G008082E0LogDown)) + ((q11EdgeS003G008082E0LogK : Rat) * L2.hi))) = q11EdgeS003G008082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082E0LogValue : QI := ⟨((239711537465 : Rat) / 137438953472), ((958846150027 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082E0LogValue_exact : logI q11EdgeS003G008082E0LogArgument = q11EdgeS003G008082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082E0LogArgument q11EdgeS003G008082E0LogK q11EdgeS003G008082E0LogPositive q11EdgeS003G008082E0LogValue q11EdgeS003G008082E0LogK_exact q11EdgeS003G008082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E0LogArgument = N3.frac (2334404809335255292729522746490721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (2334404809335255292729522746490721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2334404809335255292729522746490720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082E0LogPositive.lo = N3.frac (239711537465) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G008082E0LogPositive.hi = N3.frac (958846150027) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G008082E0LogValue.lo = N3.frac (239711537465) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G008082E0LogValue.hi = N3.frac (958846150027) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239711537465 : Int) * 137438953472 = (239711537465 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G008082E0LogPositive.lo = q11EdgeS003G008082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (958846150027 : Int) * 549755813888 = (958846150027 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G008082E0LogPositive.hi = q11EdgeS003G008082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082E0AtanMagnitude : Rat := ((48097935662672689 : Rat) / 4581854900000000)
def q11EdgeS003G008082E0AtanReduced : Rat := ((4581854900000000 : Rat) / 48097935662672689)
def q11EdgeS003G008082E0AtanRatio : Rat := ((4581854900000000 : Rat) / 48097935662672689)
def q11EdgeS003G008082E0AtanDown : Rat := ((26185129725 : Rat) / 274877906944)
def q11EdgeS003G008082E0AtanUp : Rat := ((104740518901 : Rat) / 1099511627776)
def q11EdgeS003G008082E0AtanIndex : Nat := 0
theorem q11EdgeS003G008082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082E0AtanArgument = q11EdgeS003G008082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082E0AtanArgument = N3.frac (48097935662672689) (4581854900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (0 : Int) * 4581854900000000 ≤ (48097935662672689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48097935662672689 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082E0AtanMagnitude = N3.frac (48097935662672689) (4581854900000000) := rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48097935662672689 : Int) * 4581854900000000 = (48097935662672689 : Int) * 4581854900000000 := rfl
  have hBridge11 : q11EdgeS003G008082E0AtanArgument = q11EdgeS003G008082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082E0AtanMagnitude = q11EdgeS003G008082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G008082E0AtanMagnitude = N3.frac (48097935662672689) (4581854900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (1 : Int) * 4581854900000000 < (48097935662672689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43516080762672688 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4581854900000000 * (48097935662672689 : Int) = (4581854900000000 : Int) * 1 * (48097935662672689 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082E0AtanMagnitude) = N3.frac (4581854900000000) (48097935662672689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082E0AtanReduced = N3.frac (4581854900000000) (48097935662672689) := rfl
  have hInt14 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4581854900000000 : Int) * 48097935662672689 = (4581854900000000 : Int) * 48097935662672689 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082E0AtanMagnitude) = q11EdgeS003G008082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082E0AtanIndex_exact : atIdx q11EdgeS003G008082E0AtanReduced = q11EdgeS003G008082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G008082E0AtanReduced = N3.frac (4581854900000000) (48097935662672689) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (48097935662672689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48097935662672688 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4581854900000000 : Int) * 8 < (1 : Int) * 48097935662672689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11443096462672688 rfl
  have hBridge13 : q11EdgeS003G008082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G008082E0AtanIndex]
theorem q11EdgeS003G008082E0AtanRatio_exact : (q11EdgeS003G008082E0AtanReduced - (q11EdgeS003G008082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082E0AtanReduced * ((q11EdgeS003G008082E0AtanIndex : Rat) / 4)) = q11EdgeS003G008082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G008082E0AtanReduced = N3.frac (4581854900000000) (48097935662672689) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G008082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G008082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4581854900000000 : Int) * 1 - (0 : Int) * 48097935662672689) * (48097935662672689 : Int) = (4581854900000000 : Int) * 48097935662672689 * 1 := rfl
  have hBridge16 : (q11EdgeS003G008082E0AtanReduced - ((q11EdgeS003G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (4581854900000000) (48097935662672689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4581854900000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 48097935662672689 * 1 := rfl
  have hBridge22 : (q11EdgeS003G008082E0AtanReduced * ((q11EdgeS003G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082E0AtanReduced * ((q11EdgeS003G008082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4581854900000000 : Int) * 1 * (48097935662672689 : Int) = (4581854900000000 : Int) * 48097935662672689 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082E0AtanReduced - ((q11EdgeS003G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082E0AtanReduced * ((q11EdgeS003G008082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4581854900000000) (48097935662672689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082E0AtanRatio = N3.frac (4581854900000000) (48097935662672689) := rfl
  have hInt35 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (48097935662672689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4581854900000000 : Int) * 48097935662672689 = (4581854900000000 : Int) * 48097935662672689 := rfl
  have hBridge38 : ((q11EdgeS003G008082E0AtanReduced - ((q11EdgeS003G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082E0AtanReduced * ((q11EdgeS003G008082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082E0AtanDown_exact : rdn q11EdgeS003G008082E0AtanRatio = q11EdgeS003G008082E0AtanDown := by
  have hBridge1 : q11EdgeS003G008082E0AtanRatio = N3.frac (4581854900000000) (48097935662672689) := rfl
  have hInt2 : 0 < (48097935662672689 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104740518900 : Int) * 48097935662672689 ≤ (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5288895681677900 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 < ((104740518900 : Int)+1) * 48097935662672689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42809039980994788 rfl
  have hBridge5 : (rdn q11EdgeS003G008082E0AtanRatio) = N3.frac (104740518900) 1099511627776 := root129_rdn_cert (104740518900 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104740518900 : Int) * 274877906944 = (26185129725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082E0AtanRatio) = q11EdgeS003G008082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082E0AtanUp_exact : rup q11EdgeS003G008082E0AtanRatio = q11EdgeS003G008082E0AtanUp := by
  have hBridge1 : q11EdgeS003G008082E0AtanRatio = N3.frac (4581854900000000) (48097935662672689) := rfl
  have hInt2 : 0 < (48097935662672689 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104740518901 : Int)-1) * 48097935662672689 < (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5288895681677899 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 ≤ (104740518901 : Int) * 48097935662672689 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42809039980994789 rfl
  have hBridge5 : (rup q11EdgeS003G008082E0AtanRatio) = N3.frac (104740518901) 1099511627776 := root129_rup_cert (104740518901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082E0AtanUp = N3.frac (104740518901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104740518901 : Int) * 1099511627776 = (104740518901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082E0AtanRatio) = q11EdgeS003G008082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082E0AtanH0 : Rat := ((189051672995839507313104396478936775922407008732107315913136134312281572632727549932361176538127745732571248249102177 : Rat) / (77 * 2 ^ 380))
def q11EdgeS003G008082E0AtanH1 : Rat := ((2496051877258535451536069604084036862685460059877322699246962234240494861032726431426680738357 : Rat) / (231 * 2 ^ 304))
def q11EdgeS003G008082E0AtanH2 : Rat := ((33000868784484595466622211319153399962565325546543070230516671485937237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G008082E0AtanH3 : Rat := ((62358951029657343305104962855742980040793355831 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G008082E0AtanH4 : Rat := ((824965551816621850429871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G008082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082E0AtanP1 : Rat := ((685661018715078575625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G008082E0AtanP2 : Rat := ((470131032585399332737392341817878844140625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G008082E0AtanP3 : Rat := ((322350522732076707559518975781930726838036199683149502197265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G008082E0AtanP4 : Rat := ((221023187799813809206575672064856467281549716555363450864385007599054760894775390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G008082E0AtanP5 : Rat := ((151546984106474462943026183929667290344065736514721944236698982152594729468395164734296093082427978515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G008082E0AtanP6 : Rat := ((103909859505643102187640881575606923830119434316991863310588176790021319558299163024137386549158007489090580999851226806640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G008082E0AtanH6_exact : hsum (-q11EdgeS003G008082E0AtanDown ^ 2) 6 0 = q11EdgeS003G008082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge8 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (-685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082E0AtanH5_exact : hsum (-q11EdgeS003G008082E0AtanDown ^ 2) 5 1 = q11EdgeS003G008082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge8 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (-685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-685661018715078575625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH6)) = q11EdgeS003G008082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E0AtanDown ^ 2) 5 0 q11EdgeS003G008082E0AtanH6 q11EdgeS003G008082E0AtanH5 q11EdgeS003G008082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3a6caf0c97877f15 : q11EdgeS003G008082E0AtanH4 = N3.frac (824965551816621850429871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanH4_exact : hsum (-q11EdgeS003G008082E0AtanDown ^ 2) 4 2 = q11EdgeS003G008082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge8 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (-685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E0AtanH4 = N3.frac (824965551816621850429871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a6caf0c97877f15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-685661018715078575625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-685661018715078575625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH5) = N3.frac (-685661018715078575625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-685661018715078575625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824965551816621850429871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH5)) = N3.frac (824965551816621850429871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824965551816621850429871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824965551816621850429871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH5)) = q11EdgeS003G008082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E0AtanDown ^ 2) 4 1 q11EdgeS003G008082E0AtanH5 q11EdgeS003G008082E0AtanH4 q11EdgeS003G008082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b826effde7de877 : q11EdgeS003G008082E0AtanH3 = N3.frac (62358951029657343305104962855742980040793355831) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanH3_exact : hsum (-q11EdgeS003G008082E0AtanDown ^ 2) 3 3 = q11EdgeS003G008082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge8 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (-685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E0AtanH3 = N3.frac (62358951029657343305104962855742980040793355831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b826effde7de877
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E0AtanH4 = N3.frac (824965551816621850429871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a6caf0c97877f15
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-685661018715078575625 : Int) * (824965551816621850429871 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-62849635629270208779945685719257994292499375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH4) = N3.frac (-62849635629270208779945685719257994292499375) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-62849635629270208779945685719257994292499375 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62358951029657343305104962855742980040793355831 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH4)) = N3.frac (62358951029657343305104962855742980040793355831) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62358951029657343305104962855742980040793355831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62358951029657343305104962855742980040793355831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH4)) = q11EdgeS003G008082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E0AtanDown ^ 2) 3 2 q11EdgeS003G008082E0AtanH4 q11EdgeS003G008082E0AtanH3 q11EdgeS003G008082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b3123ed5c48b0ca : q11EdgeS003G008082E0AtanH2 = N3.frac (33000868784484595466622211319153399962565325546543070230516671485937237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanH2_exact : hsum (-q11EdgeS003G008082E0AtanDown ^ 2) 2 4 = q11EdgeS003G008082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge8 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (-685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E0AtanH2 = N3.frac (33000868784484595466622211319153399962565325546543070230516671485937237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4b3123ed5c48b0ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E0AtanH3 = N3.frac (62358951029657343305104962855742980040793355831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b826effde7de877
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-685661018715078575625 : Int) * (62358951029657343305104962855742980040793355831 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-42757101888998552081510253610957005471127276405383013240595268219375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH3) = N3.frac (-42757101888998552081510253610957005471127276405383013240595268219375) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-42757101888998552081510253610957005471127276405383013240595268219375 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33000868784484595466622211319153399962565325546543070230516671485937237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH3)) = N3.frac (33000868784484595466622211319153399962565325546543070230516671485937237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33000868784484595466622211319153399962565325546543070230516671485937237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33000868784484595466622211319153399962565325546543070230516671485937237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH3)) = q11EdgeS003G008082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E0AtanDown ^ 2) 2 3 q11EdgeS003G008082E0AtanH3 q11EdgeS003G008082E0AtanH2 q11EdgeS003G008082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9a493b48c85aa80c : q11EdgeS003G008082E0AtanH1 = N3.frac (2496051877258535451536069604084036862685460059877322699246962234240494861032726431426680738357) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanH1_exact : hsum (-q11EdgeS003G008082E0AtanDown ^ 2) 1 5 = q11EdgeS003G008082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge8 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (-685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E0AtanH1 = N3.frac (2496051877258535451536069604084036862685460059877322699246962234240494861032726431426680738357) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a493b48c85aa80c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E0AtanH2 = N3.frac (33000868784484595466622211319153399962565325546543070230516671485937237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4b3123ed5c48b0ca
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-685661018715078575625 : Int) * (33000868784484595466622211319153399962565325546543070230516671485937237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-4525481861850468915551828012105677243316333706370253845587599788034300091901463530421609625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH2) = N3.frac (-4525481861850468915551828012105677243316333706370253845587599788034300091901463530421609625) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-4525481861850468915551828012105677243316333706370253845587599788034300091901463530421609625 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2496051877258535451536069604084036862685460059877322699246962234240494861032726431426680738357 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH2)) = N3.frac (2496051877258535451536069604084036862685460059877322699246962234240494861032726431426680738357) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2496051877258535451536069604084036862685460059877322699246962234240494861032726431426680738357 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2496051877258535451536069604084036862685460059877322699246962234240494861032726431426680738357 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH2)) = q11EdgeS003G008082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E0AtanDown ^ 2) 1 4 q11EdgeS003G008082E0AtanH2 q11EdgeS003G008082E0AtanH1 q11EdgeS003G008082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e5b6b5aeb6df561 : q11EdgeS003G008082E0AtanH0 = N3.frac (189051672995839507313104396478936775922407008732107315913136134312281572632727549932361176538127745732571248249102177) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanH0_exact : hsum (-q11EdgeS003G008082E0AtanDown ^ 2) 0 6 = q11EdgeS003G008082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge8 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (-685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E0AtanH0 = N3.frac (189051672995839507313104396478936775922407008732107315913136134312281572632727549932361176538127745732571248249102177) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e5b6b5aeb6df561
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E0AtanH1 = N3.frac (2496051877258535451536069604084036862685460059877322699246962234240494861032726431426680738357) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a493b48c85aa80c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-685661018715078575625 : Int) * (2496051877258535451536069604084036862685460059877322699246962234240494861032726431426680738357 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-570481824308923895988484003004365514539236507007646176365027695650963392602776135069979813505910788810648954249375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH1) = N3.frac (-570481824308923895988484003004365514539236507007646176365027695650963392602776135069979813505910788810648954249375) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-570481824308923895988484003004365514539236507007646176365027695650963392602776135069979813505910788810648954249375 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189051672995839507313104396478936775922407008732107315913136134312281572632727549932361176538127745732571248249102177 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH1)) = N3.frac (189051672995839507313104396478936775922407008732107315913136134312281572632727549932361176538127745732571248249102177) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189051672995839507313104396478936775922407008732107315913136134312281572632727549932361176538127745732571248249102177 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189051672995839507313104396478936775922407008732107315913136134312281572632727549932361176538127745732571248249102177 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082E0AtanDown ^ 2)) * q11EdgeS003G008082E0AtanH1)) = q11EdgeS003G008082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E0AtanDown ^ 2) 0 5 q11EdgeS003G008082E0AtanH1 q11EdgeS003G008082E0AtanH0 q11EdgeS003G008082E0AtanH1_exact hBridge33
theorem q11EdgeS003G008082E0AtanP0_exact : (q11EdgeS003G008082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_629d344c18d0c902 : q11EdgeS003G008082E0AtanP1 = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanP1_exact : (q11EdgeS003G008082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G008082E0AtanP1 = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_629d344c18d0c902
  have hBridge2 : q11EdgeS003G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge10 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (685661018715078575625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E0AtanP0 * (q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (685661018715078575625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (685661018715078575625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E0AtanP0 * (q11EdgeS003G008082E0AtanDown ^ 2)) = q11EdgeS003G008082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0AtanDown ^ 2) 0 q11EdgeS003G008082E0AtanP0 q11EdgeS003G008082E0AtanP1 q11EdgeS003G008082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b20a6a53183cbdd7 : q11EdgeS003G008082E0AtanP2 = N3.frac (470131032585399332737392341817878844140625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanP2_exact : (q11EdgeS003G008082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G008082E0AtanP2 = N3.frac (470131032585399332737392341817878844140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b20a6a53183cbdd7
  have hBridge2 : q11EdgeS003G008082E0AtanP1 = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_629d344c18d0c902
  have hBridge3 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge10 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (685661018715078575625 : Int) * (685661018715078575625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (470131032585399332737392341817878844140625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E0AtanP1 * (q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (470131032585399332737392341817878844140625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (470131032585399332737392341817878844140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (470131032585399332737392341817878844140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E0AtanP1 * (q11EdgeS003G008082E0AtanDown ^ 2)) = q11EdgeS003G008082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0AtanDown ^ 2) 1 q11EdgeS003G008082E0AtanP1 q11EdgeS003G008082E0AtanP2 q11EdgeS003G008082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c50cdc609327c6dd : q11EdgeS003G008082E0AtanP3 = N3.frac (322350522732076707559518975781930726838036199683149502197265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanP3_exact : (q11EdgeS003G008082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G008082E0AtanP3 = N3.frac (322350522732076707559518975781930726838036199683149502197265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c50cdc609327c6dd
  have hBridge2 : q11EdgeS003G008082E0AtanP2 = N3.frac (470131032585399332737392341817878844140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b20a6a53183cbdd7
  have hBridge3 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge10 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (470131032585399332737392341817878844140625 : Int) * (685661018715078575625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (322350522732076707559518975781930726838036199683149502197265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E0AtanP2 * (q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (322350522732076707559518975781930726838036199683149502197265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322350522732076707559518975781930726838036199683149502197265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (322350522732076707559518975781930726838036199683149502197265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E0AtanP2 * (q11EdgeS003G008082E0AtanDown ^ 2)) = q11EdgeS003G008082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0AtanDown ^ 2) 2 q11EdgeS003G008082E0AtanP2 q11EdgeS003G008082E0AtanP3 q11EdgeS003G008082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0e83b982f3eb32c7 : q11EdgeS003G008082E0AtanP4 = N3.frac (221023187799813809206575672064856467281549716555363450864385007599054760894775390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanP4_exact : (q11EdgeS003G008082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G008082E0AtanP4 = N3.frac (221023187799813809206575672064856467281549716555363450864385007599054760894775390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0e83b982f3eb32c7
  have hBridge2 : q11EdgeS003G008082E0AtanP3 = N3.frac (322350522732076707559518975781930726838036199683149502197265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c50cdc609327c6dd
  have hBridge3 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge10 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322350522732076707559518975781930726838036199683149502197265625 : Int) * (685661018715078575625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (221023187799813809206575672064856467281549716555363450864385007599054760894775390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E0AtanP3 * (q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (221023187799813809206575672064856467281549716555363450864385007599054760894775390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221023187799813809206575672064856467281549716555363450864385007599054760894775390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (221023187799813809206575672064856467281549716555363450864385007599054760894775390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E0AtanP3 * (q11EdgeS003G008082E0AtanDown ^ 2)) = q11EdgeS003G008082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0AtanDown ^ 2) 3 q11EdgeS003G008082E0AtanP3 q11EdgeS003G008082E0AtanP4 q11EdgeS003G008082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_89b29051368cfca7 : q11EdgeS003G008082E0AtanP5 = N3.frac (151546984106474462943026183929667290344065736514721944236698982152594729468395164734296093082427978515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanP5_exact : (q11EdgeS003G008082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G008082E0AtanP5 = N3.frac (151546984106474462943026183929667290344065736514721944236698982152594729468395164734296093082427978515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_89b29051368cfca7
  have hBridge2 : q11EdgeS003G008082E0AtanP4 = N3.frac (221023187799813809206575672064856467281549716555363450864385007599054760894775390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0e83b982f3eb32c7
  have hBridge3 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge10 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221023187799813809206575672064856467281549716555363450864385007599054760894775390625 : Int) * (685661018715078575625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (151546984106474462943026183929667290344065736514721944236698982152594729468395164734296093082427978515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E0AtanP4 * (q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (151546984106474462943026183929667290344065736514721944236698982152594729468395164734296093082427978515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151546984106474462943026183929667290344065736514721944236698982152594729468395164734296093082427978515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (151546984106474462943026183929667290344065736514721944236698982152594729468395164734296093082427978515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E0AtanP4 * (q11EdgeS003G008082E0AtanDown ^ 2)) = q11EdgeS003G008082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0AtanDown ^ 2) 4 q11EdgeS003G008082E0AtanP4 q11EdgeS003G008082E0AtanP5 q11EdgeS003G008082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0f13a71d371cc020 : q11EdgeS003G008082E0AtanP6 = N3.frac (103909859505643102187640881575606923830119434316991863310588176790021319558299163024137386549158007489090580999851226806640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanP6_exact : (q11EdgeS003G008082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G008082E0AtanP6 = N3.frac (103909859505643102187640881575606923830119434316991863310588176790021319558299163024137386549158007489090580999851226806640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0f13a71d371cc020
  have hBridge2 : q11EdgeS003G008082E0AtanP5 = N3.frac (151546984106474462943026183929667290344065736514721944236698982152594729468395164734296093082427978515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_89b29051368cfca7
  have hBridge3 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26185129725 : Int) * (26185129725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (685661018715078575625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E0AtanDown ^ 2) = (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanDown) := pow_two q11EdgeS003G008082E0AtanDown
  have hBridge10 : (q11EdgeS003G008082E0AtanDown ^ 2) = N3.frac (685661018715078575625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151546984106474462943026183929667290344065736514721944236698982152594729468395164734296093082427978515625 : Int) * (685661018715078575625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (103909859505643102187640881575606923830119434316991863310588176790021319558299163024137386549158007489090580999851226806640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E0AtanP5 * (q11EdgeS003G008082E0AtanDown ^ 2)) = N3.frac (103909859505643102187640881575606923830119434316991863310588176790021319558299163024137386549158007489090580999851226806640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103909859505643102187640881575606923830119434316991863310588176790021319558299163024137386549158007489090580999851226806640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (103909859505643102187640881575606923830119434316991863310588176790021319558299163024137386549158007489090580999851226806640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E0AtanP5 * (q11EdgeS003G008082E0AtanDown ^ 2)) = q11EdgeS003G008082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E0AtanDown ^ 2) 5 q11EdgeS003G008082E0AtanP5 q11EdgeS003G008082E0AtanP6 q11EdgeS003G008082E0AtanP5_exact hBridge19
def q11EdgeS003G008082E0AtanSeries : QI := ⟨((4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Rat) / (1001 * 2 ^ 494)), ((4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS003G008082E0AtanShifted : QI := ⟨((4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Rat) / (1001 * 2 ^ 494)), ((4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS003G008082E0AtanPositive : QI := ⟨((7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS003G008082E0AtanValue : QI := ⟨((1622683421101 : Rat) / 1099511627776), ((1622683421103 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_40d615a78efbf3f0 : q11EdgeS003G008082E0AtanSeries.lo = N3.frac (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdccd7ac015b1a90 : q11EdgeS003G008082E0AtanSeries.hi = N3.frac (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanSeries_exact : atser q11EdgeS003G008082E0AtanRatio = q11EdgeS003G008082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082E0AtanRatio q11EdgeS003G008082E0AtanDown q11EdgeS003G008082E0AtanUp q11EdgeS003G008082E0AtanH0 q11EdgeS003G008082E0AtanP6 q11EdgeS003G008082E0AtanSeries
    q11EdgeS003G008082E0AtanDown_exact q11EdgeS003G008082E0AtanUp_exact q11EdgeS003G008082E0AtanH0_exact q11EdgeS003G008082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E0AtanDown = N3.frac (26185129725) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G008082E0AtanUp = N3.frac (104740518901) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082E0AtanH0 = N3.frac (189051672995839507313104396478936775922407008732107315913136134312281572632727549932361176538127745732571248249102177) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e5b6b5aeb6df561
  have hBridge7 : q11EdgeS003G008082E0AtanP6 = N3.frac (103909859505643102187640881575606923830119434316991863310588176790021319558299163024137386549158007489090580999851226806640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0f13a71d371cc020
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (26185129725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26185129725 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (26185129725 : Int) * (189051672995839507313104396478936775922407008732107315913136134312281572632727549932361176538127745732571248249102177 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (4950342582124336884273724814268792707601484057899437839807026508552116640114980675560292383204501430629193293207919619524911325 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanH0) = N3.frac (4950342582124336884273724814268792707601484057899437839807026508552116640114980675560292383204501430629193293207919619524911325) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26185129725 : Int) * (103909859505643102187640881575606923830119434316991863310588176790021319558299163024137386549158007489090580999851226806640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2720893150861789000334807775770629696099871249834048712557219375297942338149743284145960773012172515624358385756724579632282257080078125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanP6) = N3.frac (2720893150861789000334807775770629696099871249834048712557219375297942338149743284145960773012172515624358385756724579632282257080078125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2720893150861789000334807775770629696099871249834048712557219375297942338149743284145960773012172515624358385756724579632282257080078125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2720893150861789000334807775770629696099871249834048712557219375297942338149743284145960773012172515624358385756724579632282257080078125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanP6) / (13 : Rat)) = N3.frac (2720893150861789000334807775770629696099871249834048712557219375297942338149743284145960773012172515624358385756724579632282257080078125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((4950342582124336884273724814268792707601484057899437839807026508552116640114980675560292383204501430629193293207919619524911325 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2720893150861789000334807775770629696099871249834048712557219375297942338149743284145960773012172515624358385756724579632282257080078125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanH0) - ((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanP6) / (13 : Rat))) = N3.frac (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((4950342582124336884273724814268792707601484057899437839807026508552116640114980675560292383204501430629193293207919619524911325 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2720893150861789000334807775770629696099871249834048712557219375297942338149743284145960773012172515624358385756724579632282257080078125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4862485032817848767798475855709742954038693409601475388811300509093911354103939333561064183196941909082403769345914676591428519394008249764610871513225 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanH0) + ((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanP6) / (13 : Rat))) = N3.frac (4862485032817848767798475855709742954038693409601475388811300509093911354103939333561064183196941909082403769345914676591428519394008249764610871513225) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((104740518901 : Int) * 274877906944 - (26185129725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G008082E0AtanUp - q11EdgeS003G008082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((4862485032817848767798475855709742954038693409601475388811300509093911354103939333561064183196941909082403769345914676591428519394008249764610871513225 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanH0) + ((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G008082E0AtanUp - q11EdgeS003G008082E0AtanDown)) = N3.frac (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082E0AtanSeries.lo = N3.frac (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40d615a78efbf3f0
  have hBridge52 : q11EdgeS003G008082E0AtanSeries.hi = N3.frac (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fdccd7ac015b1a90
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanH0) - ((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanP6) / (13 : Rat))) = q11EdgeS003G008082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanH0) + ((q11EdgeS003G008082E0AtanDown * q11EdgeS003G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G008082E0AtanUp - q11EdgeS003G008082E0AtanDown)) = q11EdgeS003G008082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f1ff749979858bb0 : q11EdgeS003G008082E0AtanShifted.lo = N3.frac (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_091747fecd88b8d7 : q11EdgeS003G008082E0AtanShifted.hi = N3.frac (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanShifted_exact : atanS q11EdgeS003G008082E0AtanReduced = q11EdgeS003G008082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082E0AtanReduced q11EdgeS003G008082E0AtanRatio q11EdgeS003G008082E0AtanIndex q11EdgeS003G008082E0AtanSeries q11EdgeS003G008082E0AtanShifted
    q11EdgeS003G008082E0AtanIndex_exact q11EdgeS003G008082E0AtanRatio_exact q11EdgeS003G008082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E0AtanSeries.lo = N3.frac (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40d615a78efbf3f0
  have hBridge5 : q11EdgeS003G008082E0AtanSeries.hi = N3.frac (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fdccd7ac015b1a90
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G008082E0AtanSeries.lo) = N3.frac (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G008082E0AtanSeries.hi) = N3.frac (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G008082E0AtanShifted.lo = N3.frac (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1ff749979858bb0
  have hBridge17 : q11EdgeS003G008082E0AtanShifted.hi = N3.frac (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_091747fecd88b8d7
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G008082E0AtanSeries.lo) = q11EdgeS003G008082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G008082E0AtanSeries.hi) = q11EdgeS003G008082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G008082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3b0ca30cb317ee57 : q11EdgeS003G008082E0AtanPositive.lo = N3.frac (7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6139ea2b934409d : q11EdgeS003G008082E0AtanPositive.hi = N3.frac (7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E0AtanPositive_exact : atanP q11EdgeS003G008082E0AtanMagnitude = q11EdgeS003G008082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082E0AtanMagnitude q11EdgeS003G008082E0AtanReduced q11EdgeS003G008082E0AtanShifted q11EdgeS003G008082E0AtanPositive
    q11EdgeS003G008082E0AtanReduced_exact q11EdgeS003G008082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E0AtanMagnitude = N3.frac (48097935662672689) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (1 : Int) * 4581854900000000 < (48097935662672689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43516080762672688 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082E0AtanShifted.lo = N3.frac (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1ff749979858bb0
  have hBridge24 : q11EdgeS003G008082E0AtanShifted.hi = N3.frac (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_091747fecd88b8d7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (4862485032864412963831749615545894834467230532090307068942372853307784742224247808914760907756911012555330318409999366775612355817142210483346440835209 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082E0AtanShifted.hi) = N3.frac (7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (4862485032817429750253243140203691393641224732628276008638826065592177542320143450440989122731183431123359894778508525400021983808744878297020539481975 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082E0AtanShifted.lo) = N3.frac (7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082E0AtanPositive.lo = N3.frac (7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3b0ca30cb317ee57
  have hBridge46 : q11EdgeS003G008082E0AtanPositive.hi = N3.frac (7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6139ea2b934409d
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082E0AtanShifted.hi) = q11EdgeS003G008082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082E0AtanShifted.lo) = q11EdgeS003G008082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082E0AtanValue_exact : atanI q11EdgeS003G008082E0AtanArgument = q11EdgeS003G008082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082E0AtanArgument q11EdgeS003G008082E0AtanMagnitude q11EdgeS003G008082E0AtanPositive q11EdgeS003G008082E0AtanValue
    q11EdgeS003G008082E0AtanMagnitude_exact q11EdgeS003G008082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E0AtanArgument = N3.frac (48097935662672689) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (0 : Int) * 4581854900000000 ≤ (48097935662672689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48097935662672689 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082E0AtanPositive.lo = N3.frac (7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3b0ca30cb317ee57
  have hBridge10 : q11EdgeS003G008082E0AtanPositive.hi = N3.frac (7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6139ea2b934409d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1622683421101 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3475542770126306737471280594447455338174377358477291538578044230084920380545707639913711441115641793111671899070563776859046590247818555181614928685709442032894738432 rfl
  have hInt13 : (7205862895977346763474883218138807596300333877632988201920316929592018375272260203507593872237833665434102778400240102337086484493280496460828515230971823845798744007 : Int) * 1099511627776 < ((1622683421101 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1407067071852299861923998822775918836910539424034639902062605952079137604702082025305704823207101118030494910386511269263365009213068278555254549714290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS003G008082E0AtanPositive.lo) = N3.frac (1622683421101) 1099511627776 := root129_rdn_cert (1622683421101 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1622683421103 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3519479971119732202663712087328264927167432632064238118331419114788045584728261888415268667111233119881059800474037502733704164057033828571131961718469607343075098623 rfl
  have hInt17 : (7205862895981827431908501367917682128094346045084060122339460498844277510615732195880527712829520571889316912146426841773739698683578617757183628700958638690752622649 : Int) * 1099511627776 ≤ (1622683421103 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1363129870858874396731567329895109247917484150447693322309231067376012400519527776804147597211509791261107008983037543388707435403853005165737516681530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS003G008082E0AtanPositive.hi) = N3.frac (1622683421103) 1099511627776 := root129_rup_cert (1622683421103 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082E0AtanValue.lo = N3.frac (1622683421101) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082E0AtanValue.hi = N3.frac (1622683421103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622683421101 : Int) * 1099511627776 = (1622683421101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082E0AtanPositive.lo) = q11EdgeS003G008082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622683421103 : Int) * 1099511627776 = (1622683421103 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082E0AtanPositive.hi) = q11EdgeS003G008082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082E0 : EV := ⟨⟨((8281875119 : Rat) / 274877906944), ((33127500875 : Rat) / 1099511627776)⟩, ⟨((239711537465 : Rat) / 274877906944), ((958846150027 : Rat) / 1099511627776)⟩, ⟨((1622683421101 : Rat) / 1099511627776), ((1622683421103 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G008082E0AtU_exact : edge q11EdgeS003G008082E0U q11EdgeS003G008082Y = q11EdgeS003G008082E0 := by
  refine q11Edge082_exact q11EdgeS003G008082E0U q11EdgeS003G008082Y q11EdgeS003G008082E0LogArgument q11EdgeS003G008082E0AtanArgument q11EdgeS003G008082E0LogValue q11EdgeS003G008082E0AtanValue q11EdgeS003G008082E0
    q11EdgeS003G008082E0LogArgument_exact q11EdgeS003G008082E0AtanArgument_exact q11EdgeS003G008082E0LogValue_exact q11EdgeS003G008082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E0U = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge5 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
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
  have hInt17 : 0 < (20200162032805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20200162032804999 rfl
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (48097935662672689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48097935662672689 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082E0LogValue.lo = N3.frac (239711537465) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G008082E0LogValue.hi = N3.frac (958846150027) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (239711537465 : Int) * (274877906944 : Int) = (239711537465 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.lo) = N3.frac (239711537465) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (958846150027 : Int) * (1099511627776 : Int) = (958846150027 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.hi) = N3.frac (958846150027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082E0AtanValue.lo = N3.frac (1622683421101) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082E0AtanValue.hi = N3.frac (1622683421103) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((239711537465 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-35166369479 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.lo) - (1 : Rat)) = N3.frac (-35166369479) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48097935662672689 : Int) * (-35166369479 : Int) * (5552578259507094665297920000 : Int) = (-1691429776690718490016459031 : Int) * 20200162032805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1691429776690718490016459031) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1622683421101 : Int) * (138814456487677366632448 : Int) = (46468124900752376530625 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082E0AtanValue.lo) = N3.frac (46468124900752376530625) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1691429776690718490016459031 : Int) * 138814456487677366632448 + (46468124900752376530625 : Int) * 5552578259507094665297920000) * (5552578259507094665297920000 : Int) = (167295219339376571208540969 : Int) * 5552578259507094665297920000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E0AtanValue.lo)) = N3.frac (167295219339376571208540969) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((958846150027 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-140665477749 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.hi) - (1 : Rat)) = N3.frac (-140665477749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (48097935662672689 : Int) * (-140665477749 : Int) * (22210313038028378661191680000 : Int) = (-6765719098730518704399497061 : Int) * 20200162032805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.hi) - (1 : Rat))) = N3.frac (-6765719098730518704399497061) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (1622683421103 : Int) * (138814456487677366632448 : Int) = (46468124900809649716875 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082E0AtanValue.hi) = N3.frac (46468124900809649716875) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6765719098730518704399497061 : Int) * 138814456487677366632448 + (46468124900809649716875 : Int) * 22210313038028378661191680000) * (22210313038028378661191680000 : Int) = (669180885399025250300502939 : Int) * 22210313038028378661191680000 * 138814456487677366632448 := rfl
  have hBridge77 : ((q11EdgeS003G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E0AtanValue.hi)) = N3.frac (669180885399025250300502939) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5552578259507094665297920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (33127500476 : Int) * 5552578259507094665297920000 ≤ (167295219339376571208540969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132359132506550897364434944 rfl
  have hInt80 : (167295219339376571208540969 : Int) * 1099511627776 < ((33127500476 : Int)+1) * 5552578259507094665297920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5420219127000543767933485055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E0AtanValue.lo))) = N3.frac (33127500476) 1099511627776 := root129_rdn_cert (33127500476 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22210313038028378661191680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((33127500875 : Int)-1) * 22210313038028378661191680000 < (669180885399025250300502939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2568454906201490529833713663 rfl
  have hInt84 : (669180885399025250300502939 : Int) * 1099511627776 ≤ (33127500875 : Int) * 22210313038028378661191680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19641858131826888131357966336 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E0AtanValue.hi))) = N3.frac (33127500875) 1099511627776 := root129_rup_cert (33127500875 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082E0.g.lo = N3.frac (8281875119) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (33127500476 : Int) * 274877906944 = (8281875119 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E0AtanValue.lo))) = q11EdgeS003G008082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082E0.g.hi = N3.frac (33127500875) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33127500875 : Int) * 1099511627776 = (33127500875 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E0AtanValue.hi))) = q11EdgeS003G008082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082E0.l.lo = N3.frac (239711537465) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (239711537465 : Int) * 274877906944 = (239711537465 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.lo) = q11EdgeS003G008082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082E0.l.hi = N3.frac (958846150027) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (958846150027 : Int) * 1099511627776 = (958846150027 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E0LogValue.hi) = q11EdgeS003G008082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082E0.a.lo = N3.frac (1622683421101) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1622683421101 : Int) * 1099511627776 = (1622683421101 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082E0AtanValue.lo = q11EdgeS003G008082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082E0.a.hi = N3.frac (1622683421103) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1622683421103 : Int) * 1099511627776 = (1622683421103 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G008082E0AtanValue.hi = q11EdgeS003G008082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082E0_exact : edge (q11EdgeS003G008082X) q11EdgeS003G008082Y = q11EdgeS003G008082E0 := by
  rw [q11EdgeS003G008082E0U_exact]
  exact q11EdgeS003G008082E0AtU_exact

end Li2Lean.P0.Q11Data
end
