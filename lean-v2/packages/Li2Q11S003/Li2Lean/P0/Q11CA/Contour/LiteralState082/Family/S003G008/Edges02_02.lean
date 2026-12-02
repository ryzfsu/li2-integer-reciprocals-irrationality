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
def q11EdgeS003G008082P02U : Rat := ((37997854646270189 : Rat) / 20200162032805000)
def q11EdgeS003G008082P02LogArgument : Rat := ((1464830352043731000013969190095721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082P02AtanArgument : Rat := ((37997854646270189 : Rat) / 4581854900000000)
theorem q11EdgeS003G008082P02U_exact : q11EdgeS003G008082X - pinnedEdge 2 = q11EdgeS003G008082P02U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 32 - (16 : Int) * 20200162032805000) * (20200162032805000 : Int) = (37997854646270189 : Int) * 20200162032805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G008082X - pinnedEdge 2) = N3.frac (37997854646270189) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082P02U = N3.frac (37997854646270189) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37997854646270189 : Int) * 20200162032805000 = (37997854646270189 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X - pinnedEdge 2) = q11EdgeS003G008082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082P02LogArgument_exact : q11EdgeS003G008082P02U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082P02LogArgument := by
  have hBridge1 : q11EdgeS003G008082P02U = N3.frac (37997854646270189) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37997854646270189 : Int) * (37997854646270189 : Int) * (408046546151576629896168025000000 : Int) = (1443836957719076990013969190095721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082P02U * q11EdgeS003G008082P02U) = N3.frac (1443836957719076990013969190095721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02U ^ 2) = (q11EdgeS003G008082P02U * q11EdgeS003G008082P02U) := pow_two q11EdgeS003G008082P02U
  have hBridge8 : (q11EdgeS003G008082P02U ^ 2) = N3.frac (1443836957719076990013969190095721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1443836957719076990013969190095721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (1464830352043731000013969190095721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082P02U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (1464830352043731000013969190095721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082P02LogArgument = N3.frac (1464830352043731000013969190095721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1464830352043731000013969190095721 : Int) * 408046546151576629896168025000000 = (1464830352043731000013969190095721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082P02U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082P02AtanArgument_exact : q11EdgeS003G008082P02U / q11EdgeS003G008082Y = q11EdgeS003G008082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G008082P02U = N3.frac (37997854646270189) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37997854646270189 : Int) * 4040032406561 * (4581854900000000 : Int) = (37997854646270189 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082P02U / q11EdgeS003G008082Y) = N3.frac (37997854646270189) (4581854900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082P02AtanArgument = N3.frac (37997854646270189) (4581854900000000) := rfl
  have hInt10 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37997854646270189 : Int) * 4581854900000000 = (37997854646270189 : Int) * 4581854900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082P02U / q11EdgeS003G008082Y) = q11EdgeS003G008082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082P02LogK : Int := 2
def q11EdgeS003G008082P02LogDown : Rat := ((986773457575 : Rat) / 1099511627776)
def q11EdgeS003G008082P02LogUp : Rat := ((123346682197 : Rat) / 137438953472)
def q11EdgeS003G008082P02LogY : Rat := ((-112738170201 : Rat) / 2086285085351)
theorem q11EdgeS003G008082P02LogK_exact : logRed q11EdgeS003G008082P02LogArgument = q11EdgeS003G008082P02LogK := by
  have hBridge1 : q11EdgeS003G008082P02LogArgument = N3.frac (1464830352043731000013969190095721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6906802241922016396925830665319 : Int) * 1464830352043731000013969190095721 + (24794459492307030076553221302669 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082P02LogArgument.num = (1464830352043731000013969190095721 : Int) ∧ q11EdgeS003G008082P02LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (-6906802241922016396925830665319) (24794459492307030076553221302669) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1464830352043731000013969190095721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1464830352043731000013969190095721 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1464830352043731000013969190095721 = 110 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1464830352043731000013969190095721 : Int) * 1 * (1632186184606306519584672100000000 : Int) = (1464830352043731000013969190095721 : Int) * 408046546151576629896168025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082P02LogArgument / pow2z (2 : Int)) = N3.frac (1464830352043731000013969190095721) (1632186184606306519584672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1632186184606306519584672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632186184606306519584672099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1464830352043731000013969190095721 : Int) * 3 ≤ (4 : Int) * 1632186184606306519584672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2134253682294033078296780829712837 rfl
  have hBridge42 : (q11EdgeS003G008082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1632186184606306519584672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632186184606306519584672099999999 rfl
  have hInt45 : (2 : Int) * 1632186184606306519584672100000000 ≤ (1464830352043731000013969190095721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1130118686918579960872563370287163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (110 : Int) - 108 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G008082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1464830352043731000013969190095721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G008082P02LogDown_exact : rdn (q11EdgeS003G008082P02LogArgument / pow2z q11EdgeS003G008082P02LogK) = q11EdgeS003G008082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P02LogArgument = N3.frac (1464830352043731000013969190095721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1632186184606306519584672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1464830352043731000013969190095721 : Int) * 1 * (1632186184606306519584672100000000 : Int) = (1464830352043731000013969190095721 : Int) * 408046546151576629896168025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P02LogArgument / pow2z q11EdgeS003G008082P02LogK) = N3.frac (1464830352043731000013969190095721) (1632186184606306519584672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1632186184606306519584672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (986773457575 : Int) * 1632186184606306519584672100000000 ≤ (1464830352043731000013969190095721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181475680800201851222416462346496 rfl
  have hInt18 : (1464830352043731000013969190095721 : Int) * 1099511627776 < ((986773457575 : Int)+1) * 1632186184606306519584672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450710503806104668362255637653503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082P02LogArgument / pow2z q11EdgeS003G008082P02LogK)) = N3.frac (986773457575) 1099511627776 := root129_rdn_cert (986773457575 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P02LogDown = N3.frac (986773457575) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (986773457575 : Int) * 1099511627776 = (986773457575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082P02LogArgument / pow2z q11EdgeS003G008082P02LogK)) = q11EdgeS003G008082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P02LogUp_exact : rup (q11EdgeS003G008082P02LogArgument / pow2z q11EdgeS003G008082P02LogK) = q11EdgeS003G008082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P02LogArgument = N3.frac (1464830352043731000013969190095721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1632186184606306519584672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1464830352043731000013969190095721 : Int) * 1 * (1632186184606306519584672100000000 : Int) = (1464830352043731000013969190095721 : Int) * 408046546151576629896168025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P02LogArgument / pow2z q11EdgeS003G008082P02LogK) = N3.frac (1464830352043731000013969190095721) (1632186184606306519584672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1632186184606306519584672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((986773457576 : Int)-1) * 1632186184606306519584672100000000 < (1464830352043731000013969190095721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1181475680800201851222416462346495 rfl
  have hInt18 : (1464830352043731000013969190095721 : Int) * 1099511627776 ≤ (986773457576 : Int) * 1632186184606306519584672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 450710503806104668362255637653504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082P02LogArgument / pow2z q11EdgeS003G008082P02LogK)) = N3.frac (986773457576) 1099511627776 := root129_rup_cert (986773457576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P02LogUp = N3.frac (123346682197) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (986773457576 : Int) * 137438953472 = (123346682197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082P02LogArgument / pow2z q11EdgeS003G008082P02LogK)) = q11EdgeS003G008082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P02LogY_exact : logCoordinate q11EdgeS003G008082P02LogDown = q11EdgeS003G008082P02LogY := by
  have hBridge1 : q11EdgeS003G008082P02LogDown = N3.frac (986773457575) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((986773457575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-112738170201 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082P02LogDown - (1 : Rat)) = N3.frac (-112738170201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((986773457575 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2086285085351 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082P02LogDown + (1 : Rat)) = N3.frac (2086285085351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-112738170201 : Int) * 1099511627776 * (2086285085351 : Int) = (-112738170201 : Int) * 1099511627776 * (2086285085351 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082P02LogDown - (1 : Rat)) / (q11EdgeS003G008082P02LogDown + (1 : Rat))) = N3.frac (-112738170201) (2086285085351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082P02LogDown = ((q11EdgeS003G008082P02LogDown - (1 : Rat)) / (q11EdgeS003G008082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082P02LogDown = N3.frac (-112738170201) (2086285085351) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt23 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-112738170201 : Int) * 2086285085351 = (-112738170201 : Int) * 2086285085351 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082P02LogDown = q11EdgeS003G008082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082P02LogH0 : Rat := ((602033313447335238501511373720060618029103328674534743717432232863326566094368023881407274090712964575051945413411316834734412 : Rat) / 601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385)
def q11EdgeS003G008082P02LogH1 : Rat := ((138424123726283110626663011835174492640152287466242077278225772617689825888816452198254291258730819681 : Rat) / 414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155)
def q11EdgeS003G008082P02LogH2 : Rat := ((6362672922408576297837408555652429589032083824959786285528305546943596417632 : Rat) / 31746996897674093846721665834403535149221802623494225371200051723463473346385)
def q11EdgeS003G008082P02LogH3 : Rat := ((208869433659192035528814080143839833739393828861271 : Rat) / 1458765012597554629262075153376799934590257638632877)
def q11EdgeS003G008082P02LogH4 : Rat := ((47992829086120749702148820 : Rat) / 430905960278444906124526899)
def q11EdgeS003G008082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P02LogP1 : Rat := ((12709895020269644380401 : Rat) / 4352585457358029354793201)
def q11EdgeS003G008082P02LogP2 : Rat := ((161541431426275103935332019097921839192920801 : Rat) / 18945000163604605574832144849049349799873475826401)
def q11EdgeS003G008082P02LogP3 : Rat := ((2053174634852044179843687411691236155369220341160212507291109621201 : Rat) / 82459732201750893108367963206242948439537149671413572392727407073931099601)
def q11EdgeS003G008082P02LogP4 : Rat := ((26095634067249941760484995885473361493927806652031188756839579203778678267764513458481601 : Rat) / 358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801)
def q11EdgeS003G008082P02LogP5 : Rat := ((331672769482118920956113120101507679455128288922794934013747234761467673882998882758124363514414516939903502001 : Rat) / 1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001)
def q11EdgeS003G008082P02LogP6 : Rat := ((4215526081199824950930765441824624166381529289293573881051108942340867429309994602586620675881616453018931952615609933369789708682401 : Rat) / 6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201)
theorem q11EdgeS003G008082P02LogH6_exact : hsum (q11EdgeS003G008082P02LogY ^ 2) 6 0 = q11EdgeS003G008082P02LogH6 := by
  have hBridge1 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt2 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge6 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge8 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082P02LogH5_exact : hsum (q11EdgeS003G008082P02LogY ^ 2) 5 1 = q11EdgeS003G008082P02LogH5 := by
  have hBridge1 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt2 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge6 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge8 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12709895020269644380401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4352585457358029354793201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH6)) = q11EdgeS003G008082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 5 0 q11EdgeS003G008082P02LogH6 q11EdgeS003G008082P02LogH5 q11EdgeS003G008082P02LogH6_exact hBridge32
theorem q11EdgeS003G008082P02LogH4_exact : hsum (q11EdgeS003G008082P02LogY ^ 2) 4 2 = q11EdgeS003G008082P02LogH4 := by
  have hBridge1 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt2 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge6 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge8 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P02LogH4 = N3.frac (47992829086120749702148820) (430905960278444906124526899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47878440030938322902725211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12709895020269644380401 : Int) * (1 : Int) * (47878440030938322902725211 : Int) = (12709895020269644380401 : Int) * 4352585457358029354793201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH5) = N3.frac (12709895020269644380401) (47878440030938322902725211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47878440030938322902725211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (430905960278444906124526899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47878440030938322902725211 + (12709895020269644380401 : Int) * 9) * (430905960278444906124526899 : Int) = (47992829086120749702148820 : Int) * 9 * 47878440030938322902725211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH5)) = N3.frac (47992829086120749702148820) (430905960278444906124526899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (430905960278444906124526899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430905960278444906124526899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47992829086120749702148820 : Int) * 430905960278444906124526899 = (47992829086120749702148820 : Int) * 430905960278444906124526899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH5)) = q11EdgeS003G008082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 4 1 q11EdgeS003G008082P02LogH5 q11EdgeS003G008082P02LogH4 q11EdgeS003G008082P02LogH5_exact hBridge32
theorem q11EdgeS003G008082P02LogH3_exact : hsum (q11EdgeS003G008082P02LogY ^ 2) 3 3 = q11EdgeS003G008082P02LogH3 := by
  have hBridge1 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt2 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge6 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge8 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P02LogH3 = N3.frac (208869433659192035528814080143839833739393828861271) (1458765012597554629262075153376799934590257638632877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P02LogH4 = N3.frac (47992829086120749702148820) (430905960278444906124526899) := rfl
  have hInt19 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (430905960278444906124526899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208395001799650661323153593339542847798608234090411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12709895020269644380401 : Int) * (47992829086120749702148820 : Int) * (208395001799650661323153593339542847798608234090411 : Int) = (67775979934482029380069543470997991540799252980 : Int) * 4352585457358029354793201 * 430905960278444906124526899 := rfl
  have hBridge23 : ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH4) = N3.frac (67775979934482029380069543470997991540799252980) (208395001799650661323153593339542847798608234090411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (208395001799650661323153593339542847798608234090411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1458765012597554629262075153376799934590257638632877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 208395001799650661323153593339542847798608234090411 + (67775979934482029380069543470997991540799252980 : Int) * 7) * (1458765012597554629262075153376799934590257638632877 : Int) = (208869433659192035528814080143839833739393828861271 : Int) * 7 * 208395001799650661323153593339542847798608234090411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH4)) = N3.frac (208869433659192035528814080143839833739393828861271) (1458765012597554629262075153376799934590257638632877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1458765012597554629262075153376799934590257638632877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1458765012597554629262075153376799934590257638632877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208869433659192035528814080143839833739393828861271 : Int) * 1458765012597554629262075153376799934590257638632877 = (208869433659192035528814080143839833739393828861271 : Int) * 1458765012597554629262075153376799934590257638632877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH4)) = q11EdgeS003G008082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 3 2 q11EdgeS003G008082P02LogH4 q11EdgeS003G008082P02LogH3 q11EdgeS003G008082P02LogH4_exact hBridge32
theorem q11EdgeS003G008082P02LogH2_exact : hsum (q11EdgeS003G008082P02LogY ^ 2) 2 4 = q11EdgeS003G008082P02LogH2 := by
  have hBridge1 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt2 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge6 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge8 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P02LogH2 = N3.frac (6362672922408576297837408555652429589032083824959786285528305546943596417632) (31746996897674093846721665834403535149221802623494225371200051723463473346385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P02LogH3 = N3.frac (208869433659192035528814080143839833739393828861271) (1458765012597554629262075153376799934590257638632877) := rfl
  have hInt19 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1458765012597554629262075153376799934590257638632877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6349399379534818769344333166880707029844360524698845074240010344692694669277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12709895020269644380401 : Int) * (208869433659192035528814080143839833739393828861271 : Int) * (6349399379534818769344333166880707029844360524698845074240010344692694669277 : Int) = (2654708574751505698615077754344511837544660052188242257659040450180349671 : Int) * 4352585457358029354793201 * 1458765012597554629262075153376799934590257638632877 := rfl
  have hBridge23 : ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH3) = N3.frac (2654708574751505698615077754344511837544660052188242257659040450180349671) (6349399379534818769344333166880707029844360524698845074240010344692694669277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6349399379534818769344333166880707029844360524698845074240010344692694669277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31746996897674093846721665834403535149221802623494225371200051723463473346385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6349399379534818769344333166880707029844360524698845074240010344692694669277 + (2654708574751505698615077754344511837544660052188242257659040450180349671 : Int) * 5) * (31746996897674093846721665834403535149221802623494225371200051723463473346385 : Int) = (6362672922408576297837408555652429589032083824959786285528305546943596417632 : Int) * 5 * 6349399379534818769344333166880707029844360524698845074240010344692694669277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH3)) = N3.frac (6362672922408576297837408555652429589032083824959786285528305546943596417632) (31746996897674093846721665834403535149221802623494225371200051723463473346385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31746996897674093846721665834403535149221802623494225371200051723463473346385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31746996897674093846721665834403535149221802623494225371200051723463473346385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6362672922408576297837408555652429589032083824959786285528305546943596417632 : Int) * 31746996897674093846721665834403535149221802623494225371200051723463473346385 = (6362672922408576297837408555652429589032083824959786285528305546943596417632 : Int) * 31746996897674093846721665834403535149221802623494225371200051723463473346385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH3)) = q11EdgeS003G008082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 2 3 q11EdgeS003G008082P02LogH3 q11EdgeS003G008082P02LogH2 q11EdgeS003G008082P02LogH3_exact hBridge32
theorem q11EdgeS003G008082P02LogH1_exact : hsum (q11EdgeS003G008082P02LogY ^ 2) 1 5 = q11EdgeS003G008082P02LogH1 := by
  have hBridge1 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt2 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge6 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge8 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P02LogH1 = N3.frac (138424123726283110626663011835174492640152287466242077278225772617689825888816452198254291258730819681) (414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P02LogH2 = N3.frac (6362672922408576297837408555652429589032083824959786285528305546943596417632) (31746996897674093846721665834403535149221802623494225371200051723463473346385) := rfl
  have hInt19 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31746996897674093846721665834403535149221802623494225371200051723463473346385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138181517011606734818789919446347719309699983692652305954068797564334307540161940754850390307115928385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12709895020269644380401 : Int) * (6362672922408576297837408555652429589032083824959786285528305546943596417632 : Int) * (138181517011606734818789919446347719309699983692652305954068797564334307540161940754850390307115928385 : Int) = (80868904892125269291030796275591110150767924529923774718991684451839449551503814467966983871630432 : Int) * 4352585457358029354793201 * 31746996897674093846721665834403535149221802623494225371200051723463473346385 := rfl
  have hBridge23 : ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH2) = N3.frac (80868904892125269291030796275591110150767924529923774718991684451839449551503814467966983871630432) (138181517011606734818789919446347719309699983692652305954068797564334307540161940754850390307115928385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138181517011606734818789919446347719309699983692652305954068797564334307540161940754850390307115928385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138181517011606734818789919446347719309699983692652305954068797564334307540161940754850390307115928385 + (80868904892125269291030796275591110150767924529923774718991684451839449551503814467966983871630432 : Int) * 3) * (414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155 : Int) = (138424123726283110626663011835174492640152287466242077278225772617689825888816452198254291258730819681 : Int) * 3 * 138181517011606734818789919446347719309699983692652305954068797564334307540161940754850390307115928385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH2)) = N3.frac (138424123726283110626663011835174492640152287466242077278225772617689825888816452198254291258730819681) (414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138424123726283110626663011835174492640152287466242077278225772617689825888816452198254291258730819681 : Int) * 414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155 = (138424123726283110626663011835174492640152287466242077278225772617689825888816452198254291258730819681 : Int) * 414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH2)) = q11EdgeS003G008082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 1 4 q11EdgeS003G008082P02LogH2 q11EdgeS003G008082P02LogH1 q11EdgeS003G008082P02LogH2_exact hBridge32
theorem q11EdgeS003G008082P02LogH0_exact : hsum (q11EdgeS003G008082P02LogY ^ 2) 0 6 = q11EdgeS003G008082P02LogH0 := by
  have hBridge1 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt2 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge6 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge8 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P02LogH0 = N3.frac (602033313447335238501511373720060618029103328674534743717432232863326566094368023881407274090712964575051945413411316834734412) (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P02LogH1 = N3.frac (138424123726283110626663011835174492640152287466242077278225772617689825888816452198254291258730819681) (414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155) := rfl
  have hInt19 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12709895020269644380401 : Int) * (138424123726283110626663011835174492640152287466242077278225772617689825888816452198254291258730819681 : Int) * (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 : Int) = (586452026944624945979552755341907610498206122171490664773698194986930210305007261480817250177061896454786583624842033824027 : Int) * 4352585457358029354793201 * 414544551034820204456369758339043157929099951077956917862206392693002922620485822264551170921347785155 := rfl
  have hBridge23 : ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH1) = N3.frac (586452026944624945979552755341907610498206122171490664773698194986930210305007261480817250177061896454786583624842033824027) (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 + (586452026944624945979552755341907610498206122171490664773698194986930210305007261480817250177061896454786583624842033824027 : Int) * 1) * (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 : Int) = (602033313447335238501511373720060618029103328674534743717432232863326566094368023881407274090712964575051945413411316834734412 : Int) * 1 * 601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH1)) = N3.frac (602033313447335238501511373720060618029103328674534743717432232863326566094368023881407274090712964575051945413411316834734412) (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (602033313447335238501511373720060618029103328674534743717432232863326566094368023881407274090712964575051945413411316834734412 : Int) * 601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 = (602033313447335238501511373720060618029103328674534743717432232863326566094368023881407274090712964575051945413411316834734412 : Int) * 601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P02LogY ^ 2) * q11EdgeS003G008082P02LogH1)) = q11EdgeS003G008082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 0 5 q11EdgeS003G008082P02LogH1 q11EdgeS003G008082P02LogH0 q11EdgeS003G008082P02LogH1_exact hBridge32
theorem q11EdgeS003G008082P02LogP0_exact : (q11EdgeS003G008082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P02LogP0 := by
  have hBridge1 : q11EdgeS003G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082P02LogP1_exact : (q11EdgeS003G008082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P02LogP1 := by
  have hBridge1 : q11EdgeS003G008082P02LogP1 = N3.frac (12709895020269644380401) (4352585457358029354793201) := rfl
  have hBridge2 : q11EdgeS003G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt4 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge8 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge10 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12709895020269644380401 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 1 * 4352585457358029354793201 := rfl
  have hBridge15 : (q11EdgeS003G008082P02LogP0 * (q11EdgeS003G008082P02LogY ^ 2)) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12709895020269644380401 : Int) * 4352585457358029354793201 = (12709895020269644380401 : Int) * 4352585457358029354793201 := rfl
  have hBridge19 : (q11EdgeS003G008082P02LogP0 * (q11EdgeS003G008082P02LogY ^ 2)) = q11EdgeS003G008082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 0 q11EdgeS003G008082P02LogP0 q11EdgeS003G008082P02LogP1 q11EdgeS003G008082P02LogP0_exact hBridge19
theorem q11EdgeS003G008082P02LogP2_exact : (q11EdgeS003G008082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P02LogP2 := by
  have hBridge1 : q11EdgeS003G008082P02LogP2 = N3.frac (161541431426275103935332019097921839192920801) (18945000163604605574832144849049349799873475826401) := rfl
  have hBridge2 : q11EdgeS003G008082P02LogP1 = N3.frac (12709895020269644380401) (4352585457358029354793201) := rfl
  have hBridge3 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt4 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge8 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge10 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge9.trans hBridge8
  have hInt11 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18945000163604605574832144849049349799873475826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12709895020269644380401 : Int) * (12709895020269644380401 : Int) * (18945000163604605574832144849049349799873475826401 : Int) = (161541431426275103935332019097921839192920801 : Int) * 4352585457358029354793201 * 4352585457358029354793201 := rfl
  have hBridge15 : (q11EdgeS003G008082P02LogP1 * (q11EdgeS003G008082P02LogY ^ 2)) = N3.frac (161541431426275103935332019097921839192920801) (18945000163604605574832144849049349799873475826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18945000163604605574832144849049349799873475826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18945000163604605574832144849049349799873475826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161541431426275103935332019097921839192920801 : Int) * 18945000163604605574832144849049349799873475826401 = (161541431426275103935332019097921839192920801 : Int) * 18945000163604605574832144849049349799873475826401 := rfl
  have hBridge19 : (q11EdgeS003G008082P02LogP1 * (q11EdgeS003G008082P02LogY ^ 2)) = q11EdgeS003G008082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 1 q11EdgeS003G008082P02LogP1 q11EdgeS003G008082P02LogP2 q11EdgeS003G008082P02LogP1_exact hBridge19
theorem q11EdgeS003G008082P02LogP3_exact : (q11EdgeS003G008082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P02LogP3 := by
  have hBridge1 : q11EdgeS003G008082P02LogP3 = N3.frac (2053174634852044179843687411691236155369220341160212507291109621201) (82459732201750893108367963206242948439537149671413572392727407073931099601) := rfl
  have hBridge2 : q11EdgeS003G008082P02LogP2 = N3.frac (161541431426275103935332019097921839192920801) (18945000163604605574832144849049349799873475826401) := rfl
  have hBridge3 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt4 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge8 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge10 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge9.trans hBridge8
  have hInt11 : (18945000163604605574832144849049349799873475826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82459732201750893108367963206242948439537149671413572392727407073931099601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161541431426275103935332019097921839192920801 : Int) * (12709895020269644380401 : Int) * (82459732201750893108367963206242948439537149671413572392727407073931099601 : Int) = (2053174634852044179843687411691236155369220341160212507291109621201 : Int) * 18945000163604605574832144849049349799873475826401 * 4352585457358029354793201 := rfl
  have hBridge15 : (q11EdgeS003G008082P02LogP2 * (q11EdgeS003G008082P02LogY ^ 2)) = N3.frac (2053174634852044179843687411691236155369220341160212507291109621201) (82459732201750893108367963206242948439537149671413572392727407073931099601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82459732201750893108367963206242948439537149671413572392727407073931099601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82459732201750893108367963206242948439537149671413572392727407073931099601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2053174634852044179843687411691236155369220341160212507291109621201 : Int) * 82459732201750893108367963206242948439537149671413572392727407073931099601 = (2053174634852044179843687411691236155369220341160212507291109621201 : Int) * 82459732201750893108367963206242948439537149671413572392727407073931099601 := rfl
  have hBridge19 : (q11EdgeS003G008082P02LogP2 * (q11EdgeS003G008082P02LogY ^ 2)) = q11EdgeS003G008082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 2 q11EdgeS003G008082P02LogP2 q11EdgeS003G008082P02LogP3 q11EdgeS003G008082P02LogP2_exact hBridge19
theorem q11EdgeS003G008082P02LogP4_exact : (q11EdgeS003G008082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P02LogP4 := by
  have hBridge1 : q11EdgeS003G008082P02LogP4 = N3.frac (26095634067249941760484995885473361493927806652031188756839579203778678267764513458481601) (358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801) := rfl
  have hBridge2 : q11EdgeS003G008082P02LogP3 = N3.frac (2053174634852044179843687411691236155369220341160212507291109621201) (82459732201750893108367963206242948439537149671413572392727407073931099601) := rfl
  have hBridge3 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt4 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge8 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge10 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge9.trans hBridge8
  have hInt11 : (82459732201750893108367963206242948439537149671413572392727407073931099601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2053174634852044179843687411691236155369220341160212507291109621201 : Int) * (12709895020269644380401 : Int) * (358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801 : Int) = (26095634067249941760484995885473361493927806652031188756839579203778678267764513458481601 : Int) * 82459732201750893108367963206242948439537149671413572392727407073931099601 * 4352585457358029354793201 := rfl
  have hBridge15 : (q11EdgeS003G008082P02LogP3 * (q11EdgeS003G008082P02LogY ^ 2)) = N3.frac (26095634067249941760484995885473361493927806652031188756839579203778678267764513458481601) (358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26095634067249941760484995885473361493927806652031188756839579203778678267764513458481601 : Int) * 358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801 = (26095634067249941760484995885473361493927806652031188756839579203778678267764513458481601 : Int) * 358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801 := rfl
  have hBridge19 : (q11EdgeS003G008082P02LogP3 * (q11EdgeS003G008082P02LogY ^ 2)) = q11EdgeS003G008082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 3 q11EdgeS003G008082P02LogP3 q11EdgeS003G008082P02LogP4 q11EdgeS003G008082P02LogP3_exact hBridge19
theorem q11EdgeS003G008082P02LogP5_exact : (q11EdgeS003G008082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P02LogP5 := by
  have hBridge1 : q11EdgeS003G008082P02LogP5 = N3.frac (331672769482118920956113120101507679455128288922794934013747234761467673882998882758124363514414516939903502001) (1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001) := rfl
  have hBridge2 : q11EdgeS003G008082P02LogP4 = N3.frac (26095634067249941760484995885473361493927806652031188756839579203778678267764513458481601) (358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801) := rfl
  have hBridge3 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt4 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge8 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge10 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge9.trans hBridge8
  have hInt11 : (358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26095634067249941760484995885473361493927806652031188756839579203778678267764513458481601 : Int) * (12709895020269644380401 : Int) * (1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001 : Int) = (331672769482118920956113120101507679455128288922794934013747234761467673882998882758124363514414516939903502001 : Int) * 358913031198978531996856933626877193012207749851044950530048824842426772831589456506104909888612801 * 4352585457358029354793201 := rfl
  have hBridge15 : (q11EdgeS003G008082P02LogP4 * (q11EdgeS003G008082P02LogY ^ 2)) = N3.frac (331672769482118920956113120101507679455128288922794934013747234761467673882998882758124363514414516939903502001) (1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (331672769482118920956113120101507679455128288922794934013747234761467673882998882758124363514414516939903502001 : Int) * 1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001 = (331672769482118920956113120101507679455128288922794934013747234761467673882998882758124363514414516939903502001 : Int) * 1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001 := rfl
  have hBridge19 : (q11EdgeS003G008082P02LogP4 * (q11EdgeS003G008082P02LogY ^ 2)) = q11EdgeS003G008082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 4 q11EdgeS003G008082P02LogP4 q11EdgeS003G008082P02LogP5 q11EdgeS003G008082P02LogP4_exact hBridge19
theorem q11EdgeS003G008082P02LogP6_exact : (q11EdgeS003G008082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P02LogP6 := by
  have hBridge1 : q11EdgeS003G008082P02LogP6 = N3.frac (4215526081199824950930765441824624166381529289293573881051108942340867429309994602586620675881616453018931952615609933369789708682401) (6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201) := rfl
  have hBridge2 : q11EdgeS003G008082P02LogP5 = N3.frac (331672769482118920956113120101507679455128288922794934013747234761467673882998882758124363514414516939903502001) (1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001) := rfl
  have hBridge3 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hInt4 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge8 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge10 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge9.trans hBridge8
  have hInt11 : (1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331672769482118920956113120101507679455128288922794934013747234761467673882998882758124363514414516939903502001 : Int) * (12709895020269644380401 : Int) * (6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201 : Int) = (4215526081199824950930765441824624166381529289293573881051108942340867429309994602586620675881616453018931952615609933369789708682401 : Int) * 1562199640052962632611770963544723923165208110525618839097814375761921132166397445766042745040352993970382230726718116366001 * 4352585457358029354793201 := rfl
  have hBridge15 : (q11EdgeS003G008082P02LogP5 * (q11EdgeS003G008082P02LogY ^ 2)) = N3.frac (4215526081199824950930765441824624166381529289293573881051108942340867429309994602586620675881616453018931952615609933369789708682401) (6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4215526081199824950930765441824624166381529289293573881051108942340867429309994602586620675881616453018931952615609933369789708682401 : Int) * 6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201 = (4215526081199824950930765441824624166381529289293573881051108942340867429309994602586620675881616453018931952615609933369789708682401 : Int) * 6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201 := rfl
  have hBridge19 : (q11EdgeS003G008082P02LogP5 * (q11EdgeS003G008082P02LogY ^ 2)) = q11EdgeS003G008082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02LogY ^ 2) 5 q11EdgeS003G008082P02LogP5 q11EdgeS003G008082P02LogP6 q11EdgeS003G008082P02LogP5_exact hBridge19
def q11EdgeS003G008082P02LogPositive : QI := ⟨((1405300613625 : Rat) / 1099511627776), ((1405300613627 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P02LogPositive_exact : logPos q11EdgeS003G008082P02LogArgument q11EdgeS003G008082P02LogK = q11EdgeS003G008082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082P02LogArgument q11EdgeS003G008082P02LogK q11EdgeS003G008082P02LogDown q11EdgeS003G008082P02LogUp q11EdgeS003G008082P02LogY q11EdgeS003G008082P02LogH0 q11EdgeS003G008082P02LogP6 q11EdgeS003G008082P02LogPositive
    q11EdgeS003G008082P02LogDown_exact q11EdgeS003G008082P02LogUp_exact q11EdgeS003G008082P02LogY_exact q11EdgeS003G008082P02LogH0_exact q11EdgeS003G008082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P02LogDown = N3.frac (986773457575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P02LogUp = N3.frac (123346682197) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G008082P02LogY = N3.frac (-112738170201) (2086285085351) := rfl
  have hBridge7 : q11EdgeS003G008082P02LogH0 = N3.frac (602033313447335238501511373720060618029103328674534743717432232863326566094368023881407274090712964575051945413411316834734412) (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385) := rfl
  have hBridge8 : q11EdgeS003G008082P02LogP6 = N3.frac (4215526081199824950930765441824624166381529289293573881051108942340867429309994602586620675881616453018931952615609933369789708682401) (6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (986773457575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 986773457574 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2086285085351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2086285085350 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-112738170201 : Int) * 1 < (0 : Int) * 2086285085351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112738170200 rfl
  have hBridge16 : q11EdgeS003G008082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082P02LogY) = N3.frac (112738170201) (2086285085351) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-112738170201) (2086285085351))
  have hInt18 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-112738170201 : Int) * (602033313447335238501511373720060618029103328674534743717432232863326566094368023881407274090712964575051945413411316834734412 : Int) * (1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 : Int) = (-67872134158097662168088317446189512483402300239525341671703790519229175979391738103874125905838255713699489860433326345333824728687656812 : Int) * 2086285085351 * 601446861420390613555531820964718710418605122552363253052658534668339635884063016619926456840535902678597158829786474800910385 := rfl
  have hBridge22 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0) = N3.frac (-67872134158097662168088317446189512483402300239525341671703790519229175979391738103874125905838255713699489860433326345333824728687656812) (1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-67872134158097662168088317446189512483402300239525341671703790519229175979391738103874125905838255713699489860433326345333824728687656812 : Int) * (1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 : Int) = (-135744268316195324336176634892379024966804600479050683343407581038458351958783476207748251811676511427398979720866652690667649457375313624 : Int) * 1 * 1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) = N3.frac (-135744268316195324336176634892379024966804600479050683343407581038458351958783476207748251811676511427398979720866652690667649457375313624) (1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14185919577432618823117767752103129944608482738815171483793905138591162738381640753303730978202785871337274740369877868679621840302207797499074171845915625164551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112738170201 : Int) * (4215526081199824950930765441824624166381529289293573881051108942340867429309994602586620675881616453018931952615609933369789708682401 : Int) * (14185919577432618823117767752103129944608482738815171483793905138591162738381640753303730978202785871337274740369877868679621840302207797499074171845915625164551 : Int) = (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601 : Int) * 2086285085351 * 6799607434784473193656761276769424221073034626626080840647984004316323026805615767940439378473384259224149543964266695003556635384736702212982359201 := rfl
  have hBridge32 : ((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) = N3.frac (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601) (14185919577432618823117767752103129944608482738815171483793905138591162738381640753303730978202785871337274740369877868679621840302207797499074171845915625164551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2086285085351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-112738170201 : Int) * (-112738170201 : Int) * (4352585457358029354793201 : Int) = (12709895020269644380401 : Int) * 2086285085351 * 2086285085351 := rfl
  have hBridge37 : (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) = N3.frac (12709895020269644380401) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082P02LogY ^ 2) = (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogY) := pow_two q11EdgeS003G008082P02LogY
  have hBridge39 : (q11EdgeS003G008082P02LogY ^ 2) = N3.frac (12709895020269644380401) (4352585457358029354793201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4352585457358029354793201 - (12709895020269644380401 : Int) * 1) * (4352585457358029354793201 : Int) = (4339875562337759710412800 : Int) * 1 * 4352585457358029354793201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2)) = N3.frac (4339875562337759710412800) (4352585457358029354793201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14185919577432618823117767752103129944608482738815171483793905138591162738381640753303730978202785871337274740369877868679621840302207797499074171845915625164551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4352585457358029354793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14144495566264645679777606508167561704157663453718265575712354213024219531992709208626250688825512795637978967942898182739113808055260753083890987771555007692800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4339875562337759710412800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601 : Int) * 4352585457358029354793201 * (14144495566264645679777606508167561704157663453718265575712354213024219531992709208626250688825512795637978967942898182739113808055260753083890987771555007692800 : Int) = (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601 : Int) * 14185919577432618823117767752103129944608482738815171483793905138591162738381640753303730978202785871337274740369877868679621840302207797499074171845915625164551 * (4339875562337759710412800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))) = N3.frac (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601) (14144495566264645679777606508167561704157663453718265575712354213024219531992709208626250688825512795637978967942898182739113808055260753083890987771555007692800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14144495566264645679777606508167561704157663453718265575712354213024219531992709208626250688825512795637978967942898182739113808055260753083890987771555007692800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7072247783132322839888803254083780852078831726859132787856177106512109765996354604313125344412756397818989483971449091369556904027630376541945493885777503846400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601 : Int) * (7072247783132322839888803254083780852078831726859132787856177106512109765996354604313125344412756397818989483971449091369556904027630376541945493885777503846400 : Int) = (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601 : Int) * 1 * 14144495566264645679777606508167561704157663453718265575712354213024219531992709208626250688825512795637978967942898182739113808055260753083890987771555007692800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2)))) = N3.frac (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601) (7072247783132322839888803254083780852078831726859132787856177106512109765996354604313125344412756397818989483971449091369556904027630376541945493885777503846400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G008082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G008082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G008082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G008082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((123346682197 : Int) * 1099511627776 - (986773457575 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G008082P02LogUp - q11EdgeS003G008082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (986773457575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (986773457575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (986773457575 : Int) = (1 : Int) * 1099511627776 * (986773457575 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082P02LogUp - q11EdgeS003G008082P02LogDown) / q11EdgeS003G008082P02LogDown) = N3.frac (1) (986773457575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7072247783132322839888803254083780852078831726859132787856177106512109765996354604313125344412756397818989483971449091369556904027630376541945493885777503846400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-135744268316195324336176634892379024966804600479050683343407581038458351958783476207748251811676511427398979720866652690667649457375313624 : Int) * 7072247783132322839888803254083780852078831726859132787856177106512109765996354604313125344412756397818989483971449091369556904027630376541945493885777503846400 - (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601 : Int) * 1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135) * (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 : Int) = (-58911323279287628760494896367341756235893564809240160862373728937849770916942659639247917436720465899404326506055798057172465463053290768230427541614898983008997 : Int) * 1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 * 7072247783132322839888803254083780852078831726859132787856177106512109765996354604313125344412756397818989483971449091369556904027630376541945493885777503846400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))))) = N3.frac (-58911323279287628760494896367341756235893564809240160862373728937849770916942659639247917436720465899404326506055798057172465463053290768230427541614898983008997) (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-58911323279287628760494896367341756235893564809240160862373728937849770916942659639247917436720465899404326506055798057172465463053290768230427541614898983008997 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800) * (10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 : Int) = (13275402123070417617479581759837004799693910259694624334490121014748352533843795698123877320648738552937067057091070107486927140328519865744171976605153260946963355953771872879 : Int) * 544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))))) + ((q11EdgeS003G008082P02LogK : Rat) * L2.lo)) = N3.frac (13275402123070417617479581759837004799693910259694624334490121014748352533843795698123877320648738552937067057091070107486927140328519865744171976605153260946963355953771872879) (10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7072247783132322839888803254083780852078831726859132787856177106512109765996354604313125344412756397818989483971449091369556904027630376541945493885777503846400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-135744268316195324336176634892379024966804600479050683343407581038458351958783476207748251811676511427398979720866652690667649457375313624 : Int) * 7072247783132322839888803254083780852078831726859132787856177106512109765996354604313125344412756397818989483971449091369556904027630376541945493885777503846400 + (475250696829060411609439107747633443262378591319045499257508048721417807603527507496801796602967331407450270749215899797669621649014731391332601 : Int) * 1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135) * (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 : Int) = (-58911323279287555571887584692038368382270971673689898456070665804842885260703156540905546493484311391927649649086761309830770083804721927108693593346264717788443 : Int) * 1254789616612530700293461962679574625925386241042522984361721722297995549727838672969565799536900463516396903030147178861122733302227270135 * 7072247783132322839888803254083780852078831726859132787856177106512109765996354604313125344412756397818989483971449091369556904027630376541945493885777503846400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))))) = N3.frac (-58911323279287555571887584692038368382270971673689898456070665804842885260703156540905546493484311391927649649086761309830770083804721927108693593346264717788443) (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (986773457575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-58911323279287555571887584692038368382270971673689898456070665804842885260703156540905546493484311391927649649086761309830770083804721927108693593346264717788443 : Int) * 986773457575 + (1 : Int) * 544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800) * (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 : Int) = (-58911323278735693262336358051494993356880508129826503369586594466535105243395233612016242552244674982344947114839320325943905143232543017374273501525292429280539 : Int) * 544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 * 986773457575 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))))) + ((q11EdgeS003G008082P02LogUp - q11EdgeS003G008082P02LogDown) / q11EdgeS003G008082P02LogDown)) = N3.frac (-58911323278735693262336358051494993356880508129826503369586594466535105243395233612016242552244674982344947114839320325943905143232543017374273501525292429280539) (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-58911323278735693262336358051494993356880508129826503369586594466535105243395233612016242552244674982344947114839320325943905143232543017374273501525292429280539 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800) * (10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 : Int) = (13275402123080944951678488934413747746249161045151139832537134765916622113213860954273828107018810527235994377461859486921373183349766793213941755873606127152482414296865930641 : Int) * 544563079301188858671437850564451125610070042968153224664925637201432451981719304532110651519782242632062190265801580035455881610127538993729803029204867796172800 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))))) + ((q11EdgeS003G008082P02LogUp - q11EdgeS003G008082P02LogDown) / q11EdgeS003G008082P02LogDown)) + ((q11EdgeS003G008082P02LogK : Rat) * L2.hi)) = N3.frac (13275402123080944951678488934413747746249161045151139832537134765916622113213860954273828107018810527235994377461859486921373183349766793213941755873606127152482414296865930641) (10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1405300613625 : Int) * 10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 ≤ (13275402123070417617479581759837004799693910259694624334490121014748352533843795698123877320648738552937067057091070107486927140328519865744171976605153260946963355953771872879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1594376909464440232630646321390814392447639516408152412105726754683737435425617846629377023070999413410405799666363365040970898005120370104956810269082708955412956153437487104 rfl
  have hInt115 : (13275402123070417617479581759837004799693910259694624334490121014748352533843795698123877320648738552937067057091070107486927140328519865744171976605153260946963355953771872879 : Int) * 1099511627776 < ((1405300613625 : Int)+1) * 10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8792339538388435642297596372785880966020798497968549413320863920697588324113400870795218838741253444409383901143145531509319812637265856429501407908805547044587043846562512895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))))) + ((q11EdgeS003G008082P02LogK : Rat) * L2.lo))) = N3.frac (1405300613625) 1099511627776 := root129_rdn_cert (1405300613625 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1405300613627 : Int)-1) * 10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 < (13275402123080944951678488934413747746249161045151139832537134765916622113213860954273828107018810527235994377461859486921373183349766793213941755873606127152482414296865930641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2782586822793944836902044626504482071175104024674889109559042973665690152661382993253851952950360987195090562877521515624014362887913178999327998854194846761473894323025084415 rfl
  have hInt119 : (13275402123080944951678488934413747746249161045151139832537134765916622113213860954273828107018810527235994377461859486921373183349766793213941755873606127152482414296865930641 : Int) * 1099511627776 ≤ (1405300613627 : Int) * 10386716447852875874928242694176695358468438014376701825426590675381325759539018717424595861812252857819789700809508896550290710642386226534458218177888256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7604129625058931038026198067672213287293333989701812715867547701715635606877635724170743908861891870624699137931987380926276347754473047535130219323693409238526105676974915584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))))) + ((q11EdgeS003G008082P02LogUp - q11EdgeS003G008082P02LogDown) / q11EdgeS003G008082P02LogDown)) + ((q11EdgeS003G008082P02LogK : Rat) * L2.hi))) = N3.frac (1405300613627) 1099511627776 := root129_rup_cert (1405300613627 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082P02LogPositive.lo = N3.frac (1405300613625) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G008082P02LogPositive.hi = N3.frac (1405300613627) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1405300613625 : Int) * 1099511627776 = (1405300613625 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))))) + ((q11EdgeS003G008082P02LogK : Rat) * L2.lo))) = q11EdgeS003G008082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1405300613627 : Int) * 1099511627776 = (1405300613627 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082P02LogY * q11EdgeS003G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P02LogY) * q11EdgeS003G008082P02LogP6) / ((1 : Rat) - (q11EdgeS003G008082P02LogY ^ 2))))) + ((q11EdgeS003G008082P02LogUp - q11EdgeS003G008082P02LogDown) / q11EdgeS003G008082P02LogDown)) + ((q11EdgeS003G008082P02LogK : Rat) * L2.hi))) = q11EdgeS003G008082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082P02LogValue : QI := ⟨((1405300613625 : Rat) / 1099511627776), ((1405300613627 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P02LogValue_exact : logI q11EdgeS003G008082P02LogArgument = q11EdgeS003G008082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082P02LogArgument q11EdgeS003G008082P02LogK q11EdgeS003G008082P02LogPositive q11EdgeS003G008082P02LogValue q11EdgeS003G008082P02LogK_exact q11EdgeS003G008082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P02LogArgument = N3.frac (1464830352043731000013969190095721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (1464830352043731000013969190095721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464830352043731000013969190095720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P02LogPositive.lo = N3.frac (1405300613625) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G008082P02LogPositive.hi = N3.frac (1405300613627) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G008082P02LogValue.lo = N3.frac (1405300613625) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G008082P02LogValue.hi = N3.frac (1405300613627) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1405300613625 : Int) * 1099511627776 = (1405300613625 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G008082P02LogPositive.lo = q11EdgeS003G008082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1405300613627 : Int) * 1099511627776 = (1405300613627 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G008082P02LogPositive.hi = q11EdgeS003G008082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082P02AtanMagnitude : Rat := ((37997854646270189 : Rat) / 4581854900000000)
def q11EdgeS003G008082P02AtanReduced : Rat := ((4581854900000000 : Rat) / 37997854646270189)
def q11EdgeS003G008082P02AtanRatio : Rat := ((4581854900000000 : Rat) / 37997854646270189)
def q11EdgeS003G008082P02AtanDown : Rat := ((66290620697 : Rat) / 549755813888)
def q11EdgeS003G008082P02AtanUp : Rat := ((132581241395 : Rat) / 1099511627776)
def q11EdgeS003G008082P02AtanIndex : Nat := 0
theorem q11EdgeS003G008082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082P02AtanArgument = q11EdgeS003G008082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082P02AtanArgument = N3.frac (37997854646270189) (4581854900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (0 : Int) * 4581854900000000 ≤ (37997854646270189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37997854646270189 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082P02AtanMagnitude = N3.frac (37997854646270189) (4581854900000000) := rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37997854646270189 : Int) * 4581854900000000 = (37997854646270189 : Int) * 4581854900000000 := rfl
  have hBridge11 : q11EdgeS003G008082P02AtanArgument = q11EdgeS003G008082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082P02AtanMagnitude = q11EdgeS003G008082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G008082P02AtanMagnitude = N3.frac (37997854646270189) (4581854900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (1 : Int) * 4581854900000000 < (37997854646270189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33415999746270188 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4581854900000000 * (37997854646270189 : Int) = (4581854900000000 : Int) * 1 * (37997854646270189 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082P02AtanMagnitude) = N3.frac (4581854900000000) (37997854646270189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082P02AtanReduced = N3.frac (4581854900000000) (37997854646270189) := rfl
  have hInt14 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4581854900000000 : Int) * 37997854646270189 = (4581854900000000 : Int) * 37997854646270189 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082P02AtanMagnitude) = q11EdgeS003G008082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082P02AtanIndex_exact : atIdx q11EdgeS003G008082P02AtanReduced = q11EdgeS003G008082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G008082P02AtanReduced = N3.frac (4581854900000000) (37997854646270189) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (37997854646270189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37997854646270188 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4581854900000000 : Int) * 8 < (1 : Int) * 37997854646270189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1343015446270188 rfl
  have hBridge13 : q11EdgeS003G008082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G008082P02AtanIndex]
theorem q11EdgeS003G008082P02AtanRatio_exact : (q11EdgeS003G008082P02AtanReduced - (q11EdgeS003G008082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082P02AtanReduced * ((q11EdgeS003G008082P02AtanIndex : Rat) / 4)) = q11EdgeS003G008082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G008082P02AtanReduced = N3.frac (4581854900000000) (37997854646270189) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G008082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G008082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4581854900000000 : Int) * 1 - (0 : Int) * 37997854646270189) * (37997854646270189 : Int) = (4581854900000000 : Int) * 37997854646270189 * 1 := rfl
  have hBridge16 : (q11EdgeS003G008082P02AtanReduced - ((q11EdgeS003G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4581854900000000) (37997854646270189) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4581854900000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 37997854646270189 * 1 := rfl
  have hBridge22 : (q11EdgeS003G008082P02AtanReduced * ((q11EdgeS003G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082P02AtanReduced * ((q11EdgeS003G008082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4581854900000000 : Int) * 1 * (37997854646270189 : Int) = (4581854900000000 : Int) * 37997854646270189 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P02AtanReduced - ((q11EdgeS003G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P02AtanReduced * ((q11EdgeS003G008082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4581854900000000) (37997854646270189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082P02AtanRatio = N3.frac (4581854900000000) (37997854646270189) := rfl
  have hInt35 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (37997854646270189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4581854900000000 : Int) * 37997854646270189 = (4581854900000000 : Int) * 37997854646270189 := rfl
  have hBridge38 : ((q11EdgeS003G008082P02AtanReduced - ((q11EdgeS003G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P02AtanReduced * ((q11EdgeS003G008082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082P02AtanDown_exact : rdn q11EdgeS003G008082P02AtanRatio = q11EdgeS003G008082P02AtanDown := by
  have hBridge1 : q11EdgeS003G008082P02AtanRatio = N3.frac (4581854900000000) (37997854646270189) := rfl
  have hInt2 : 0 < (37997854646270189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132581241394 : Int) * 37997854646270189 ≤ (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21169292844996534 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 < ((132581241394 : Int)+1) * 37997854646270189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16828561801273654 rfl
  have hBridge5 : (rdn q11EdgeS003G008082P02AtanRatio) = N3.frac (132581241394) 1099511627776 := root129_rdn_cert (132581241394 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132581241394 : Int) * 549755813888 = (66290620697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082P02AtanRatio) = q11EdgeS003G008082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082P02AtanUp_exact : rup q11EdgeS003G008082P02AtanRatio = q11EdgeS003G008082P02AtanUp := by
  have hBridge1 : q11EdgeS003G008082P02AtanRatio = N3.frac (4581854900000000) (37997854646270189) := rfl
  have hInt2 : 0 < (37997854646270189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132581241395 : Int)-1) * 37997854646270189 < (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21169292844996533 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 ≤ (132581241395 : Int) * 37997854646270189 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16828561801273655 rfl
  have hBridge5 : (rup q11EdgeS003G008082P02AtanRatio) = N3.frac (132581241395) 1099511627776 := root129_rup_cert (132581241395 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P02AtanUp = N3.frac (132581241395) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132581241395 : Int) * 1099511627776 = (132581241395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082P02AtanRatio) = q11EdgeS003G008082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082P02AtanH0 : Rat := ((1242257913417973689366071379384336544814726463584969175977611548991794483639021068720784068432064367309745070916448565091 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G008082P02AtanH1 : Rat := ((1364823312939920443187708199609004621923059730470436876668647894936258219591245293764978626858221 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G008082P02AtanH2 : Rat := ((2705023624034719950180714097447055346747402407416612340147432427605361091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G008082P02AtanH3 : Rat := ((8941991209654455719705479414025575865910565076575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G008082P02AtanH4 : Rat := ((3284995986408688507549703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G008082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P02AtanP1 : Rat := ((4394446392393524765809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G008082P02AtanP2 : Rat := ((19311159095620464638698871763561028295424481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G008082P02AtanP3 : Rat := ((84861853420686753193498224180343177173865897118758693351770370129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G008082P02AtanP4 : Rat := ((372920865616365001726856189214136203785538678063968907157152892487926904728559974119361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G008082P02AtanP5 : Rat := ((1638780752556105634300626547937355118568252326941590116802968315096010546019666508167656142324644638537728049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G008082P02AtanP6 : Rat := ((7201534165994123994085198024793944702594004428911514007869771239100939739544278317333178545470130793621009335034956094693655476641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G008082P02AtanH6_exact : hsum (-q11EdgeS003G008082P02AtanDown ^ 2) 6 0 = q11EdgeS003G008082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge8 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (-4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082P02AtanH5_exact : hsum (-q11EdgeS003G008082P02AtanDown ^ 2) 5 1 = q11EdgeS003G008082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge8 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (-4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4394446392393524765809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH6)) = q11EdgeS003G008082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P02AtanDown ^ 2) 5 0 q11EdgeS003G008082P02AtanH6 q11EdgeS003G008082P02AtanH5 q11EdgeS003G008082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_202761c9f2a88bb6 : q11EdgeS003G008082P02AtanH4 = N3.frac (3284995986408688507549703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanH4_exact : hsum (-q11EdgeS003G008082P02AtanDown ^ 2) 4 2 = q11EdgeS003G008082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge8 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (-4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P02AtanH4 = N3.frac (3284995986408688507549703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_202761c9f2a88bb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4394446392393524765809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4394446392393524765809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH5) = N3.frac (-4394446392393524765809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4394446392393524765809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3284995986408688507549703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH5)) = N3.frac (3284995986408688507549703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3284995986408688507549703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3284995986408688507549703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH5)) = q11EdgeS003G008082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P02AtanDown ^ 2) 4 1 q11EdgeS003G008082P02AtanH5 q11EdgeS003G008082P02AtanH4 q11EdgeS003G008082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f663b4b0496a2b3f : q11EdgeS003G008082P02AtanH3 = N3.frac (8941991209654455719705479414025575865910565076575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanH3_exact : hsum (-q11EdgeS003G008082P02AtanDown ^ 2) 3 3 = q11EdgeS003G008082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge8 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (-4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P02AtanH3 = N3.frac (8941991209654455719705479414025575865910565076575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f663b4b0496a2b3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P02AtanH4 = N3.frac (3284995986408688507549703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_202761c9f2a88bb6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4394446392393524765809 : Int) * (3284995986408688507549703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-14435738761500869525688641200917902601502504727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH4) = N3.frac (-14435738761500869525688641200917902601502504727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-14435738761500869525688641200917902601502504727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8941991209654455719705479414025575865910565076575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH4)) = N3.frac (8941991209654455719705479414025575865910565076575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8941991209654455719705479414025575865910565076575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8941991209654455719705479414025575865910565076575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH4)) = q11EdgeS003G008082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P02AtanDown ^ 2) 3 2 q11EdgeS003G008082P02AtanH4 q11EdgeS003G008082P02AtanH3 q11EdgeS003G008082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13fd758398a3c67a : q11EdgeS003G008082P02AtanH2 = N3.frac (2705023624034719950180714097447055346747402407416612340147432427605361091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanH2_exact : hsum (-q11EdgeS003G008082P02AtanDown ^ 2) 2 4 = q11EdgeS003G008082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge8 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (-4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P02AtanH2 = N3.frac (2705023624034719950180714097447055346747402407416612340147432427605361091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13fd758398a3c67a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P02AtanH3 = N3.frac (8941991209654455719705479414025575865910565076575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f663b4b0496a2b3f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4394446392393524765809 : Int) * (8941991209654455719705479414025575865910565076575 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-5613585858868661928689844802929346484647349112572147139385433003832025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH3) = N3.frac (-5613585858868661928689844802929346484647349112572147139385433003832025) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-5613585858868661928689844802929346484647349112572147139385433003832025 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2705023624034719950180714097447055346747402407416612340147432427605361091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH3)) = N3.frac (2705023624034719950180714097447055346747402407416612340147432427605361091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2705023624034719950180714097447055346747402407416612340147432427605361091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2705023624034719950180714097447055346747402407416612340147432427605361091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH3)) = q11EdgeS003G008082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P02AtanDown ^ 2) 2 3 q11EdgeS003G008082P02AtanH3 q11EdgeS003G008082P02AtanH2 q11EdgeS003G008082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b2319519645ddb4d : q11EdgeS003G008082P02AtanH1 = N3.frac (1364823312939920443187708199609004621923059730470436876668647894936258219591245293764978626858221) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanH1_exact : hsum (-q11EdgeS003G008082P02AtanDown ^ 2) 1 5 = q11EdgeS003G008082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge8 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (-4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P02AtanH1 = N3.frac (1364823312939920443187708199609004621923059730470436876668647894936258219591245293764978626858221) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b2319519645ddb4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P02AtanH2 = N3.frac (2705023624034719950180714097447055346747402407416612340147432427605361091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13fd758398a3c67a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4394446392393524765809 : Int) * (2705023624034719950180714097447055346747402407416612340147432427605361091 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-11887081305978633355958134445589514441964668704749478961281266355406838040808185742008655737619 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH2) = N3.frac (-11887081305978633355958134445589514441964668704749478961281266355406838040808185742008655737619) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-11887081305978633355958134445589514441964668704749478961281266355406838040808185742008655737619 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1364823312939920443187708199609004621923059730470436876668647894936258219591245293764978626858221 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH2)) = N3.frac (1364823312939920443187708199609004621923059730470436876668647894936258219591245293764978626858221) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1364823312939920443187708199609004621923059730470436876668647894936258219591245293764978626858221 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1364823312939920443187708199609004621923059730470436876668647894936258219591245293764978626858221 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH2)) = q11EdgeS003G008082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P02AtanDown ^ 2) 1 4 q11EdgeS003G008082P02AtanH2 q11EdgeS003G008082P02AtanH1 q11EdgeS003G008082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ec2bc03ec564114a : q11EdgeS003G008082P02AtanH0 = N3.frac (1242257913417973689366071379384336544814726463584969175977611548991794483639021068720784068432064367309745070916448565091) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanH0_exact : hsum (-q11EdgeS003G008082P02AtanDown ^ 2) 0 6 = q11EdgeS003G008082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge8 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (-4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P02AtanH0 = N3.frac (1242257913417973689366071379384336544814726463584969175977611548991794483639021068720784068432064367309745070916448565091) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec2bc03ec564114a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P02AtanH1 = N3.frac (1364823312939920443187708199609004621923059730470436876668647894936258219591245293764978626858221) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b2319519645ddb4d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4394446392393524765809 : Int) * (1364823312939920443187708199609004621923059730470436876668647894936258219591245293764978626858221 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-5997642883803412078928610988213140530199676503376174462990386054709982082010563448819886522689760191008903816471365789 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH1) = N3.frac (-5997642883803412078928610988213140530199676503376174462990386054709982082010563448819886522689760191008903816471365789) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-5997642883803412078928610988213140530199676503376174462990386054709982082010563448819886522689760191008903816471365789 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1242257913417973689366071379384336544814726463584969175977611548991794483639021068720784068432064367309745070916448565091 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH1)) = N3.frac (1242257913417973689366071379384336544814726463584969175977611548991794483639021068720784068432064367309745070916448565091) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1242257913417973689366071379384336544814726463584969175977611548991794483639021068720784068432064367309745070916448565091 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1242257913417973689366071379384336544814726463584969175977611548991794483639021068720784068432064367309745070916448565091 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P02AtanDown ^ 2)) * q11EdgeS003G008082P02AtanH1)) = q11EdgeS003G008082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P02AtanDown ^ 2) 0 5 q11EdgeS003G008082P02AtanH1 q11EdgeS003G008082P02AtanH0 q11EdgeS003G008082P02AtanH1_exact hBridge33
theorem q11EdgeS003G008082P02AtanP0_exact : (q11EdgeS003G008082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f55b43ac58f6fb47 : q11EdgeS003G008082P02AtanP1 = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanP1_exact : (q11EdgeS003G008082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G008082P02AtanP1 = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f55b43ac58f6fb47
  have hBridge2 : q11EdgeS003G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge10 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4394446392393524765809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P02AtanP0 * (q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4394446392393524765809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4394446392393524765809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P02AtanP0 * (q11EdgeS003G008082P02AtanDown ^ 2)) = q11EdgeS003G008082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02AtanDown ^ 2) 0 q11EdgeS003G008082P02AtanP0 q11EdgeS003G008082P02AtanP1 q11EdgeS003G008082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2fc1497882298fbb : q11EdgeS003G008082P02AtanP2 = N3.frac (19311159095620464638698871763561028295424481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanP2_exact : (q11EdgeS003G008082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G008082P02AtanP2 = N3.frac (19311159095620464638698871763561028295424481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fc1497882298fbb
  have hBridge2 : q11EdgeS003G008082P02AtanP1 = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f55b43ac58f6fb47
  have hBridge3 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge10 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4394446392393524765809 : Int) * (4394446392393524765809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19311159095620464638698871763561028295424481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P02AtanP1 * (q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (19311159095620464638698871763561028295424481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19311159095620464638698871763561028295424481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19311159095620464638698871763561028295424481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P02AtanP1 * (q11EdgeS003G008082P02AtanDown ^ 2)) = q11EdgeS003G008082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02AtanDown ^ 2) 1 q11EdgeS003G008082P02AtanP1 q11EdgeS003G008082P02AtanP2 q11EdgeS003G008082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1eb49f809b8c7b62 : q11EdgeS003G008082P02AtanP3 = N3.frac (84861853420686753193498224180343177173865897118758693351770370129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanP3_exact : (q11EdgeS003G008082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G008082P02AtanP3 = N3.frac (84861853420686753193498224180343177173865897118758693351770370129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1eb49f809b8c7b62
  have hBridge2 : q11EdgeS003G008082P02AtanP2 = N3.frac (19311159095620464638698871763561028295424481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fc1497882298fbb
  have hBridge3 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge10 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19311159095620464638698871763561028295424481 : Int) * (4394446392393524765809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (84861853420686753193498224180343177173865897118758693351770370129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P02AtanP2 * (q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (84861853420686753193498224180343177173865897118758693351770370129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84861853420686753193498224180343177173865897118758693351770370129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (84861853420686753193498224180343177173865897118758693351770370129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P02AtanP2 * (q11EdgeS003G008082P02AtanDown ^ 2)) = q11EdgeS003G008082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02AtanDown ^ 2) 2 q11EdgeS003G008082P02AtanP2 q11EdgeS003G008082P02AtanP3 q11EdgeS003G008082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c2de8eb02b6333d6 : q11EdgeS003G008082P02AtanP4 = N3.frac (372920865616365001726856189214136203785538678063968907157152892487926904728559974119361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanP4_exact : (q11EdgeS003G008082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G008082P02AtanP4 = N3.frac (372920865616365001726856189214136203785538678063968907157152892487926904728559974119361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c2de8eb02b6333d6
  have hBridge2 : q11EdgeS003G008082P02AtanP3 = N3.frac (84861853420686753193498224180343177173865897118758693351770370129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1eb49f809b8c7b62
  have hBridge3 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge10 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84861853420686753193498224180343177173865897118758693351770370129 : Int) * (4394446392393524765809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (372920865616365001726856189214136203785538678063968907157152892487926904728559974119361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P02AtanP3 * (q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (372920865616365001726856189214136203785538678063968907157152892487926904728559974119361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372920865616365001726856189214136203785538678063968907157152892487926904728559974119361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (372920865616365001726856189214136203785538678063968907157152892487926904728559974119361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P02AtanP3 * (q11EdgeS003G008082P02AtanDown ^ 2)) = q11EdgeS003G008082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02AtanDown ^ 2) 3 q11EdgeS003G008082P02AtanP3 q11EdgeS003G008082P02AtanP4 q11EdgeS003G008082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b71f7c9202df831 : q11EdgeS003G008082P02AtanP5 = N3.frac (1638780752556105634300626547937355118568252326941590116802968315096010546019666508167656142324644638537728049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanP5_exact : (q11EdgeS003G008082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G008082P02AtanP5 = N3.frac (1638780752556105634300626547937355118568252326941590116802968315096010546019666508167656142324644638537728049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b71f7c9202df831
  have hBridge2 : q11EdgeS003G008082P02AtanP4 = N3.frac (372920865616365001726856189214136203785538678063968907157152892487926904728559974119361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c2de8eb02b6333d6
  have hBridge3 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge10 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (372920865616365001726856189214136203785538678063968907157152892487926904728559974119361 : Int) * (4394446392393524765809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1638780752556105634300626547937355118568252326941590116802968315096010546019666508167656142324644638537728049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P02AtanP4 * (q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (1638780752556105634300626547937355118568252326941590116802968315096010546019666508167656142324644638537728049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1638780752556105634300626547937355118568252326941590116802968315096010546019666508167656142324644638537728049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1638780752556105634300626547937355118568252326941590116802968315096010546019666508167656142324644638537728049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P02AtanP4 * (q11EdgeS003G008082P02AtanDown ^ 2)) = q11EdgeS003G008082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02AtanDown ^ 2) 4 q11EdgeS003G008082P02AtanP4 q11EdgeS003G008082P02AtanP5 q11EdgeS003G008082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_befadc380efc65d3 : q11EdgeS003G008082P02AtanP6 = N3.frac (7201534165994123994085198024793944702594004428911514007869771239100939739544278317333178545470130793621009335034956094693655476641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanP6_exact : (q11EdgeS003G008082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G008082P02AtanP6 = N3.frac (7201534165994123994085198024793944702594004428911514007869771239100939739544278317333178545470130793621009335034956094693655476641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_befadc380efc65d3
  have hBridge2 : q11EdgeS003G008082P02AtanP5 = N3.frac (1638780752556105634300626547937355118568252326941590116802968315096010546019666508167656142324644638537728049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b71f7c9202df831
  have hBridge3 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66290620697 : Int) * (66290620697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4394446392393524765809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P02AtanDown ^ 2) = (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanDown) := pow_two q11EdgeS003G008082P02AtanDown
  have hBridge10 : (q11EdgeS003G008082P02AtanDown ^ 2) = N3.frac (4394446392393524765809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1638780752556105634300626547937355118568252326941590116802968315096010546019666508167656142324644638537728049 : Int) * (4394446392393524765809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7201534165994123994085198024793944702594004428911514007869771239100939739544278317333178545470130793621009335034956094693655476641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P02AtanP5 * (q11EdgeS003G008082P02AtanDown ^ 2)) = N3.frac (7201534165994123994085198024793944702594004428911514007869771239100939739544278317333178545470130793621009335034956094693655476641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7201534165994123994085198024793944702594004428911514007869771239100939739544278317333178545470130793621009335034956094693655476641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7201534165994123994085198024793944702594004428911514007869771239100939739544278317333178545470130793621009335034956094693655476641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P02AtanP5 * (q11EdgeS003G008082P02AtanDown ^ 2)) = q11EdgeS003G008082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P02AtanDown ^ 2) 5 q11EdgeS003G008082P02AtanP5 q11EdgeS003G008082P02AtanP6 q11EdgeS003G008082P02AtanP5_exact hBridge19
def q11EdgeS003G008082P02AtanSeries : QI := ⟨((323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Rat) / (6435 * 2 ^ 507)), ((323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G008082P02AtanShifted : QI := ⟨((323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Rat) / (6435 * 2 ^ 507)), ((323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G008082P02AtanPositive : QI := ⟨((74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853 : Rat) / (122737884521484375 * 2 ^ 507)), ((74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS003G008082P02AtanValue : QI := ⟨((1595164613743 : Rat) / 1099511627776), ((797582306873 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b2c442298aa96624 : q11EdgeS003G008082P02AtanSeries.lo = N3.frac (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13684fe1e442cf2e : q11EdgeS003G008082P02AtanSeries.hi = N3.frac (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanSeries_exact : atser q11EdgeS003G008082P02AtanRatio = q11EdgeS003G008082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082P02AtanRatio q11EdgeS003G008082P02AtanDown q11EdgeS003G008082P02AtanUp q11EdgeS003G008082P02AtanH0 q11EdgeS003G008082P02AtanP6 q11EdgeS003G008082P02AtanSeries
    q11EdgeS003G008082P02AtanDown_exact q11EdgeS003G008082P02AtanUp_exact q11EdgeS003G008082P02AtanH0_exact q11EdgeS003G008082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P02AtanDown = N3.frac (66290620697) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G008082P02AtanUp = N3.frac (132581241395) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082P02AtanH0 = N3.frac (1242257913417973689366071379384336544814726463584969175977611548991794483639021068720784068432064367309745070916448565091) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec2bc03ec564114a
  have hBridge7 : q11EdgeS003G008082P02AtanP6 = N3.frac (7201534165994123994085198024793944702594004428911514007869771239100939739544278317333178545470130793621009335034956094693655476641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_befadc380efc65d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (66290620697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66290620697 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (66290620697 : Int) * (1242257913417973689366071379384336544814726463584969175977611548991794483639021068720784068432064367309745070916448565091 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (82350048146237560664091940191794639275308574137319374475168491358221680880291317934961067680870470486019596807887658006757396288427 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanH0) = N3.frac (82350048146237560664091940191794639275308574137319374475168491358221680880291317934961067680870470486019596807887658006757396288427) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66290620697 : Int) * (7201534165994123994085198024793944702594004428911514007869771239100939739544278317333178545470130793621009335034956094693655476641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (477394169834402709622688533763748989862051619583311275671697278183400091570383725570935139531138607982909916999098467709385529614405274638777 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanP6) = N3.frac (477394169834402709622688533763748989862051619583311275671697278183400091570383725570935139531138607982909916999098467709385529614405274638777) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (477394169834402709622688533763748989862051619583311275671697278183400091570383725570935139531138607982909916999098467709385529614405274638777 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (477394169834402709622688533763748989862051619583311275671697278183400091570383725570935139531138607982909916999098467709385529614405274638777 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanP6) / (13 : Rat)) = N3.frac (477394169834402709622688533763748989862051619583311275671697278183400091570383725570935139531138607982909916999098467709385529614405274638777) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((82350048146237560664091940191794639275308574137319374475168491358221680880291317934961067680870470486019596807887658006757396288427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (477394169834402709622688533763748989862051619583311275671697278183400091570383725570935139531138607982909916999098467709385529614405274638777 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanH0) - ((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanP6) / (13 : Rat))) = N3.frac (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((82350048146237560664091940191794639275308574137319374475168491358221680880291317934961067680870470486019596807887658006757396288427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (477394169834402709622688533763748989862051619583311275671697278183400091570383725570935139531138607982909916999098467709385529614405274638777 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (323554073214343165115558025411177695736691279951642931902126922123775040780476127888559929603528199006948647625148964684586914321879846185587388125637426359 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanH0) + ((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanP6) / (13 : Rat))) = N3.frac (323554073214343165115558025411177695736691279951642931902126922123775040780476127888559929603528199006948647625148964684586914321879846185587388125637426359) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((132581241395 : Int) * 549755813888 - (66290620697 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G008082P02AtanUp - q11EdgeS003G008082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((323554073214343165115558025411177695736691279951642931902126922123775040780476127888559929603528199006948647625148964684586914321879846185587388125637426359 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanH0) + ((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P02AtanUp - q11EdgeS003G008082P02AtanDown)) = N3.frac (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082P02AtanSeries.lo = N3.frac (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2c442298aa96624
  have hBridge52 : q11EdgeS003G008082P02AtanSeries.hi = N3.frac (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13684fe1e442cf2e
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanH0) - ((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanP6) / (13 : Rat))) = q11EdgeS003G008082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanH0) + ((q11EdgeS003G008082P02AtanDown * q11EdgeS003G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P02AtanUp - q11EdgeS003G008082P02AtanDown)) = q11EdgeS003G008082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d10c5e68c718ee5e : q11EdgeS003G008082P02AtanShifted.lo = N3.frac (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ad240525f691b3e : q11EdgeS003G008082P02AtanShifted.hi = N3.frac (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanShifted_exact : atanS q11EdgeS003G008082P02AtanReduced = q11EdgeS003G008082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082P02AtanReduced q11EdgeS003G008082P02AtanRatio q11EdgeS003G008082P02AtanIndex q11EdgeS003G008082P02AtanSeries q11EdgeS003G008082P02AtanShifted
    q11EdgeS003G008082P02AtanIndex_exact q11EdgeS003G008082P02AtanRatio_exact q11EdgeS003G008082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P02AtanSeries.lo = N3.frac (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2c442298aa96624
  have hBridge5 : q11EdgeS003G008082P02AtanSeries.hi = N3.frac (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13684fe1e442cf2e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G008082P02AtanSeries.lo) = N3.frac (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G008082P02AtanSeries.hi) = N3.frac (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G008082P02AtanShifted.lo = N3.frac (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d10c5e68c718ee5e
  have hBridge17 : q11EdgeS003G008082P02AtanShifted.hi = N3.frac (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ad240525f691b3e
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G008082P02AtanSeries.lo) = q11EdgeS003G008082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G008082P02AtanSeries.hi) = q11EdgeS003G008082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G008082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fb3e8b325f813ac3 : q11EdgeS003G008082P02AtanPositive.lo = N3.frac (74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39fa939d63cddf95 : q11EdgeS003G008082P02AtanPositive.hi = N3.frac (74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P02AtanPositive_exact : atanP q11EdgeS003G008082P02AtanMagnitude = q11EdgeS003G008082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082P02AtanMagnitude q11EdgeS003G008082P02AtanReduced q11EdgeS003G008082P02AtanShifted q11EdgeS003G008082P02AtanPositive
    q11EdgeS003G008082P02AtanReduced_exact q11EdgeS003G008082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P02AtanMagnitude = N3.frac (37997854646270189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (1 : Int) * 4581854900000000 < (37997854646270189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33415999746270188 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082P02AtanShifted.lo = N3.frac (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d10c5e68c718ee5e
  have hBridge24 : q11EdgeS003G008082P02AtanShifted.hi = N3.frac (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ad240525f691b3e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (323554073216795368719230316672034699908287840642254776268343851976775367322857630224900895395212057621842882346146704711657989958883289511209485307759738039 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P02AtanShifted.hi) = N3.frac (74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (323554073213870544887421966728651234088265168451679500798739443960860060475074561797905249715212973218812820403245883866757806838847554511269126903745037129 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P02AtanShifted.lo) = N3.frac (74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082P02AtanPositive.lo = N3.frac (74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb3e8b325f813ac3
  have hBridge46 : q11EdgeS003G008082P02AtanPositive.hi = N3.frac (74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39fa939d63cddf95
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P02AtanShifted.hi) = q11EdgeS003G008082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P02AtanShifted.lo) = q11EdgeS003G008082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082P02AtanValue_exact : atanI q11EdgeS003G008082P02AtanArgument = q11EdgeS003G008082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082P02AtanArgument q11EdgeS003G008082P02AtanMagnitude q11EdgeS003G008082P02AtanPositive q11EdgeS003G008082P02AtanValue
    q11EdgeS003G008082P02AtanMagnitude_exact q11EdgeS003G008082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P02AtanArgument = N3.frac (37997854646270189) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (0 : Int) * 4581854900000000 ≤ (37997854646270189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37997854646270189 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P02AtanPositive.lo = N3.frac (74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb3e8b325f813ac3
  have hBridge10 : q11EdgeS003G008082P02AtanPositive.hi = N3.frac (74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39fa939d63cddf95
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1595164613743 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42381857052755867884795112132507985012373527372947196140407092194292180652054334130362209644713885318919796388123715417896929130384469448404416745695975106028751896444928 rfl
  have hInt13 : (74609154019796830556953396461932228975327789081402049909913075077338960882177120491476629380605892199243943788948672234299489337584016133833276015631291422791237687402853 : Int) * 1099511627776 < ((1595164613743 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9044579865729661738092767992212719442006578990058472610386315895792343224566956789251664974712856017178728544397888725033522641765854048417285097657624893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS003G008082P02AtanPositive.lo) = N3.frac (1595164613743) 1099511627776 := root129_rdn_cert (1595164613743 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1595164613746 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 866984983750082478503603498803048911074613923278516833850341859044291180016886047197925796308903524507513280506566725874590509433879485503723745849023887170034410192895 rfl
  have hInt17 : (74609154019852617144578699383664996776564609161930119593333130974447783988500192078035214797535367908965724975837096621768025616116934651830726248201429883193742192713371 : Int) * 1099511627776 ≤ (1595164613746 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50559451934735447144384276625917655543305492439727151916943066231040232696604404872415948823117837811591011652015037417055861262716444011317978097504576112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS003G008082P02AtanPositive.hi) = N3.frac (1595164613746) 1099511627776 := root129_rup_cert (1595164613746 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082P02AtanValue.lo = N3.frac (1595164613743) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082P02AtanValue.hi = N3.frac (797582306873) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595164613743 : Int) * 1099511627776 = (1595164613743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082P02AtanPositive.lo) = q11EdgeS003G008082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595164613746 : Int) * 549755813888 = (797582306873 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082P02AtanPositive.hi) = q11EdgeS003G008082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082P02 : EV := ⟨⟨((-384703151109 : Rat) / 1099511627776), ((-384703151105 : Rat) / 1099511627776)⟩, ⟨((1405300613625 : Rat) / 2199023255552), ((1405300613627 : Rat) / 2199023255552)⟩, ⟨((1595164613743 : Rat) / 1099511627776), ((797582306873 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G008082P02AtU_exact : edge q11EdgeS003G008082P02U q11EdgeS003G008082Y = q11EdgeS003G008082P02 := by
  refine q11Edge082_exact q11EdgeS003G008082P02U q11EdgeS003G008082Y q11EdgeS003G008082P02LogArgument q11EdgeS003G008082P02AtanArgument q11EdgeS003G008082P02LogValue q11EdgeS003G008082P02AtanValue q11EdgeS003G008082P02
    q11EdgeS003G008082P02LogArgument_exact q11EdgeS003G008082P02AtanArgument_exact q11EdgeS003G008082P02LogValue_exact q11EdgeS003G008082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P02U = N3.frac (37997854646270189) (20200162032805000) := rfl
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
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (37997854646270189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37997854646270189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082P02LogValue.lo = N3.frac (1405300613625) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G008082P02LogValue.hi = N3.frac (1405300613627) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1405300613625 : Int) * (2199023255552 : Int) = (1405300613625 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.lo) = N3.frac (1405300613625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1405300613627 : Int) * (2199023255552 : Int) = (1405300613627 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.hi) = N3.frac (1405300613627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082P02AtanValue.lo = N3.frac (1595164613743) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082P02AtanValue.hi = N3.frac (797582306873) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1405300613625 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-793722641927 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.lo) - (1 : Rat)) = N3.frac (-793722641927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37997854646270189 : Int) * (-793722641927 : Int) * (44420626076056757322383360000 : Int) = (-30159757577395706469741614203 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.lo) - (1 : Rat))) = N3.frac (-30159757577395706469741614203) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1595164613743 : Int) * (138814456487677366632448 : Int) = (45680080011156074316875 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082P02AtanValue.lo) = N3.frac (45680080011156074316875) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-30159757577395706469741614203 : Int) * 138814456487677366632448 + (45680080011156074316875 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (-15542131973825762688341614203 : Int) * 44420626076056757322383360000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P02AtanValue.lo)) = N3.frac (-15542131973825762688341614203) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1405300613627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-793722641925 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.hi) - (1 : Rat)) = N3.frac (-793722641925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1776825043042270292895334400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (37997854646270189 : Int) * (-793722641925 : Int) * (1776825043042270292895334400 : Int) = (-1206390303092788430417962953 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1206390303092788430417962953) (1776825043042270292895334400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (797582306873 : Int) * (69407228243838683316224 : Int) = (22840040005620992048125 : Int) * 4040032406561 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082P02AtanValue.hi) = N3.frac (22840040005620992048125) (69407228243838683316224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1776825043042270292895334400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1776825043042270292895334400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1206390303092788430417962953 : Int) * 69407228243838683316224 + (22840040005620992048125 : Int) * 1776825043042270292895334400) * (1776825043042270292895334400 : Int) = (-621685278948891033985962953 : Int) * 1776825043042270292895334400 * 69407228243838683316224 := rfl
  have hBridge77 : ((q11EdgeS003G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P02AtanValue.hi)) = N3.frac (-621685278948891033985962953) (1776825043042270292895334400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-384703151109 : Int) * 44420626076056757322383360000 ≤ (-15542131973825762688341614203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43068279390213959807215337472 rfl
  have hInt80 : (-15542131973825762688341614203 : Int) * 1099511627776 < ((-384703151109 : Int)+1) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1352346685842797515168022527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P02AtanValue.lo))) = N3.frac (-384703151109) 1099511627776 := root129_rdn_cert (-384703151109 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1776825043042270292895334400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-384703151105 : Int)-1) * 1776825043042270292895334400 < (-621685278948891033985962953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943655345050843937738063871 rfl
  have hInt84 : (-621685278948891033985962953 : Int) * 1099511627776 ≤ (-384703151105 : Int) * 1776825043042270292895334400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 833169697991426355157270528 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P02AtanValue.hi))) = N3.frac (-384703151105) 1099511627776 := root129_rup_cert (-384703151105 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082P02.g.lo = N3.frac (-384703151109) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-384703151109 : Int) * 1099511627776 = (-384703151109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P02AtanValue.lo))) = q11EdgeS003G008082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082P02.g.hi = N3.frac (-384703151105) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-384703151105 : Int) * 1099511627776 = (-384703151105 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P02AtanValue.hi))) = q11EdgeS003G008082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082P02.l.lo = N3.frac (1405300613625) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1405300613625 : Int) * 2199023255552 = (1405300613625 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.lo) = q11EdgeS003G008082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082P02.l.hi = N3.frac (1405300613627) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1405300613627 : Int) * 2199023255552 = (1405300613627 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P02LogValue.hi) = q11EdgeS003G008082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082P02.a.lo = N3.frac (1595164613743) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1595164613743 : Int) * 1099511627776 = (1595164613743 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082P02AtanValue.lo = q11EdgeS003G008082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082P02.a.hi = N3.frac (797582306873) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (797582306873 : Int) * 549755813888 = (797582306873 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G008082P02AtanValue.hi = q11EdgeS003G008082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082P02_exact : edge (q11EdgeS003G008082X - pinnedEdge 2) q11EdgeS003G008082Y = q11EdgeS003G008082P02 := by
  rw [q11EdgeS003G008082P02U_exact]
  exact q11EdgeS003G008082P02AtU_exact

end Li2Lean.P0.Q11Data
end
