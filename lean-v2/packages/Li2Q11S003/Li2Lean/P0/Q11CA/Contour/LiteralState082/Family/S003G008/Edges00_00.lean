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
def q11EdgeS003G008082P00U : Rat := ((43047895154471439 : Rat) / 20200162032805000)
def q11EdgeS003G008082P00LogArgument : Rat := ((1874114671555019607003235466730721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082P00AtanArgument : Rat := ((43047895154471439 : Rat) / 4581854900000000)
theorem q11EdgeS003G008082P00U_exact : q11EdgeS003G008082X - pinnedEdge 0 = q11EdgeS003G008082P00U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 32 - (8 : Int) * 20200162032805000) * (20200162032805000 : Int) = (43047895154471439 : Int) * 20200162032805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G008082X - pinnedEdge 0) = N3.frac (43047895154471439) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082P00U = N3.frac (43047895154471439) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43047895154471439 : Int) * 20200162032805000 = (43047895154471439 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X - pinnedEdge 0) = q11EdgeS003G008082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082P00LogArgument_exact : q11EdgeS003G008082P00U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082P00LogArgument := by
  have hBridge1 : q11EdgeS003G008082P00U = N3.frac (43047895154471439) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43047895154471439 : Int) * (43047895154471439 : Int) * (408046546151576629896168025000000 : Int) = (1853121277230365597003235466730721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082P00U * q11EdgeS003G008082P00U) = N3.frac (1853121277230365597003235466730721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00U ^ 2) = (q11EdgeS003G008082P00U * q11EdgeS003G008082P00U) := pow_two q11EdgeS003G008082P00U
  have hBridge8 : (q11EdgeS003G008082P00U ^ 2) = N3.frac (1853121277230365597003235466730721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1853121277230365597003235466730721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (1874114671555019607003235466730721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082P00U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (1874114671555019607003235466730721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082P00LogArgument = N3.frac (1874114671555019607003235466730721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1874114671555019607003235466730721 : Int) * 408046546151576629896168025000000 = (1874114671555019607003235466730721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082P00U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082P00AtanArgument_exact : q11EdgeS003G008082P00U / q11EdgeS003G008082Y = q11EdgeS003G008082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G008082P00U = N3.frac (43047895154471439) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43047895154471439 : Int) * 4040032406561 * (4581854900000000 : Int) = (43047895154471439 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082P00U / q11EdgeS003G008082Y) = N3.frac (43047895154471439) (4581854900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082P00AtanArgument = N3.frac (43047895154471439) (4581854900000000) := rfl
  have hInt10 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (43047895154471439 : Int) * 4581854900000000 = (43047895154471439 : Int) * 4581854900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082P00U / q11EdgeS003G008082Y) = q11EdgeS003G008082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082P00LogK : Int := 2
def q11EdgeS003G008082P00LogDown : Rat := ((315621295627 : Rat) / 274877906944)
def q11EdgeS003G008082P00LogUp : Rat := ((1262485182509 : Rat) / 1099511627776)
def q11EdgeS003G008082P00LogY : Rat := ((40743388683 : Rat) / 590499202571)
theorem q11EdgeS003G008082P00LogK_exact : logRed q11EdgeS003G008082P00LogArgument = q11EdgeS003G008082P00LogK := by
  have hBridge1 : q11EdgeS003G008082P00LogArgument = N3.frac (1874114671555019607003235466730721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-52397928177531776020849534900319 : Int) * 1874114671555019607003235466730721 + (240658147661713868629635703597182 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082P00LogArgument.num = (1874114671555019607003235466730721 : Int) ∧ q11EdgeS003G008082P00LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (-52397928177531776020849534900319) (240658147661713868629635703597182) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1874114671555019607003235466730721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1874114671555019607003235466730721 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1874114671555019607003235466730721 = 110 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1874114671555019607003235466730721 : Int) * 1 * (1632186184606306519584672100000000 : Int) = (1874114671555019607003235466730721 : Int) * 408046546151576629896168025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082P00LogArgument / pow2z (2 : Int)) = N3.frac (1874114671555019607003235466730721) (1632186184606306519584672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1874114671555019607003235466730721 : Int) * 3 ≤ (4 : Int) * 1632186184606306519584672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 906400723760167257328981999807837 rfl
  have hBridge42 : (q11EdgeS003G008082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1632186184606306519584672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632186184606306519584672099999999 rfl
  have hInt45 : (2 : Int) * 1632186184606306519584672100000000 ≤ (1874114671555019607003235466730721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2357971645452445781840362200192163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (110 : Int) - 108 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G008082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1874114671555019607003235466730721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G008082P00LogDown_exact : rdn (q11EdgeS003G008082P00LogArgument / pow2z q11EdgeS003G008082P00LogK) = q11EdgeS003G008082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P00LogArgument = N3.frac (1874114671555019607003235466730721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1632186184606306519584672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1874114671555019607003235466730721 : Int) * 1 * (1632186184606306519584672100000000 : Int) = (1874114671555019607003235466730721 : Int) * 408046546151576629896168025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P00LogArgument / pow2z q11EdgeS003G008082P00LogK) = N3.frac (1874114671555019607003235466730721) (1632186184606306519584672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1632186184606306519584672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1262485182508 : Int) * 1632186184606306519584672100000000 ≤ (1874114671555019607003235466730721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614146734078204795874512976106496 rfl
  have hInt18 : (1874114671555019607003235466730721 : Int) * 1099511627776 < ((1262485182508 : Int)+1) * 1632186184606306519584672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1018039450528101723710159123893503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082P00LogArgument / pow2z q11EdgeS003G008082P00LogK)) = N3.frac (1262485182508) 1099511627776 := root129_rdn_cert (1262485182508 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P00LogDown = N3.frac (315621295627) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1262485182508 : Int) * 274877906944 = (315621295627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082P00LogArgument / pow2z q11EdgeS003G008082P00LogK)) = q11EdgeS003G008082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P00LogUp_exact : rup (q11EdgeS003G008082P00LogArgument / pow2z q11EdgeS003G008082P00LogK) = q11EdgeS003G008082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P00LogArgument = N3.frac (1874114671555019607003235466730721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1632186184606306519584672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1874114671555019607003235466730721 : Int) * 1 * (1632186184606306519584672100000000 : Int) = (1874114671555019607003235466730721 : Int) * 408046546151576629896168025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P00LogArgument / pow2z q11EdgeS003G008082P00LogK) = N3.frac (1874114671555019607003235466730721) (1632186184606306519584672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1632186184606306519584672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1262485182509 : Int)-1) * 1632186184606306519584672100000000 < (1874114671555019607003235466730721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614146734078204795874512976106495 rfl
  have hInt18 : (1874114671555019607003235466730721 : Int) * 1099511627776 ≤ (1262485182509 : Int) * 1632186184606306519584672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018039450528101723710159123893504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082P00LogArgument / pow2z q11EdgeS003G008082P00LogK)) = N3.frac (1262485182509) 1099511627776 := root129_rup_cert (1262485182509 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P00LogUp = N3.frac (1262485182509) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1262485182509 : Int) * 1099511627776 = (1262485182509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082P00LogArgument / pow2z q11EdgeS003G008082P00LogK)) = q11EdgeS003G008082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P00LogY_exact : logCoordinate q11EdgeS003G008082P00LogDown = q11EdgeS003G008082P00LogY := by
  have hBridge1 : q11EdgeS003G008082P00LogDown = N3.frac (315621295627) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((315621295627 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (40743388683 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082P00LogDown - (1 : Rat)) = N3.frac (40743388683) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((315621295627 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (590499202571 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082P00LogDown + (1 : Rat)) = N3.frac (590499202571) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40743388683 : Int) * 274877906944 * (590499202571 : Int) = (40743388683 : Int) * 274877906944 * (590499202571 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082P00LogDown - (1 : Rat)) / (q11EdgeS003G008082P00LogDown + (1 : Rat))) = N3.frac (40743388683) (590499202571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082P00LogDown = ((q11EdgeS003G008082P00LogDown - (1 : Rat)) / (q11EdgeS003G008082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082P00LogDown = N3.frac (40743388683) (590499202571) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt23 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40743388683 : Int) * 590499202571 = (40743388683 : Int) * 590499202571 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082P00LogDown = q11EdgeS003G008082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082P00LogH0 : Rat := ((1987670992148780901499425672826575545009411913466400351907545743393543305299310061308007735853717021864428495741191004972 : Rat) / 1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385)
def q11EdgeS003G008082P00LogH1 : Rat := ((5707662017703144798324882729352132359629887135549904939387796641683287143424829412552058233845249 : Rat) / 17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955)
def q11EdgeS003G008082P00LogH2 : Rat := ((3275566483114585452976090855575315453602629968119846004918695188077744992 : Rat) / 16322122098582650584844075462537927642585496939374725260218732093557084585)
def q11EdgeS003G008082P00LogH3 : Rat := ((1342398094026388655779350579011100562617044326535 : Rat) / 9361985993266711074550684568919263723470165269437)
def q11EdgeS003G008082P00LogH4 : Rat := ((3850522604099221935380852 : Rat) / 34520241515461702407994059)
def q11EdgeS003G008082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P00LogP1 : Rat := ((1660023721374012474489 : Rat) / 348689308236986893010041)
def q11EdgeS003G008082P00LogP2 : Rat := ((2755678755524425000343180038211384875811121 : Rat) / 121584233678788455513645254141808619785326821681)
def q11EdgeS003G008082P00LogP3 : Rat := ((4574492102656963525705570277261832746393769606654908326194992169 : Rat) / 42395122333980910609984611591007604266455836206168117559009693749498921)
def q11EdgeS003G008082P00LogP4 : Rat := ((7593765403648643689348159461863347385997822630489971844321655136926879048047667276641 : Rat) / 14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761)
def q11EdgeS003G008082P00LogP5 : Rat := ((12605830704606051463102488869765530852988998003573626586591744149274803583667146569755845963721652118111449 : Rat) / 5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201)
def q11EdgeS003G008082P00LogP6 : Rat := ((20925977997270927323716011495587901667314687489518952928947808775109995754591928957365279911688280154839957094003820133971324561 : Rat) / 1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241)
theorem q11EdgeS003G008082P00LogH6_exact : hsum (q11EdgeS003G008082P00LogY ^ 2) 6 0 = q11EdgeS003G008082P00LogH6 := by
  have hBridge1 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt2 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge6 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge8 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082P00LogH5_exact : hsum (q11EdgeS003G008082P00LogY ^ 2) 5 1 = q11EdgeS003G008082P00LogH5 := by
  have hBridge1 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt2 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge6 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge8 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1660023721374012474489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 348689308236986893010041 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH6)) = q11EdgeS003G008082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 5 0 q11EdgeS003G008082P00LogH6 q11EdgeS003G008082P00LogH5 q11EdgeS003G008082P00LogH6_exact hBridge32
theorem q11EdgeS003G008082P00LogH4_exact : hsum (q11EdgeS003G008082P00LogY ^ 2) 4 2 = q11EdgeS003G008082P00LogH4 := by
  have hBridge1 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt2 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge6 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge8 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P00LogH4 = N3.frac (3850522604099221935380852) (34520241515461702407994059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3835582390606855823110451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1660023721374012474489 : Int) * (1 : Int) * (3835582390606855823110451 : Int) = (1660023721374012474489 : Int) * 348689308236986893010041 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH5) = N3.frac (1660023721374012474489) (3835582390606855823110451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3835582390606855823110451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34520241515461702407994059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3835582390606855823110451 + (1660023721374012474489 : Int) * 9) * (34520241515461702407994059 : Int) = (3850522604099221935380852 : Int) * 9 * 3835582390606855823110451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH5)) = N3.frac (3850522604099221935380852) (34520241515461702407994059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34520241515461702407994059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34520241515461702407994059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3850522604099221935380852 : Int) * 34520241515461702407994059 = (3850522604099221935380852 : Int) * 34520241515461702407994059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH5)) = q11EdgeS003G008082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 4 1 q11EdgeS003G008082P00LogH5 q11EdgeS003G008082P00LogH4 q11EdgeS003G008082P00LogH5_exact hBridge32
theorem q11EdgeS003G008082P00LogH3_exact : hsum (q11EdgeS003G008082P00LogY ^ 2) 3 3 = q11EdgeS003G008082P00LogH3 := by
  have hBridge1 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt2 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge6 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge8 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P00LogH3 = N3.frac (1342398094026388655779350579011100562617044326535) (9361985993266711074550684568919263723470165269437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P00LogH4 = N3.frac (3850522604099221935380852) (34520241515461702407994059) := rfl
  have hInt19 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34520241515461702407994059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1337426570466673010650097795559894817638595038491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1660023721374012474489 : Int) * (3850522604099221935380852 : Int) * (1337426570466673010650097795559894817638595038491 : Int) = (710217651387949304178969064457963568349898292 : Int) * 348689308236986893010041 * 34520241515461702407994059 := rfl
  have hBridge23 : ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH4) = N3.frac (710217651387949304178969064457963568349898292) (1337426570466673010650097795559894817638595038491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1337426570466673010650097795559894817638595038491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9361985993266711074550684568919263723470165269437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1337426570466673010650097795559894817638595038491 + (710217651387949304178969064457963568349898292 : Int) * 7) * (9361985993266711074550684568919263723470165269437 : Int) = (1342398094026388655779350579011100562617044326535 : Int) * 7 * 1337426570466673010650097795559894817638595038491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH4)) = N3.frac (1342398094026388655779350579011100562617044326535) (9361985993266711074550684568919263723470165269437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9361985993266711074550684568919263723470165269437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9361985993266711074550684568919263723470165269437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1342398094026388655779350579011100562617044326535 : Int) * 9361985993266711074550684568919263723470165269437 = (1342398094026388655779350579011100562617044326535 : Int) * 9361985993266711074550684568919263723470165269437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH4)) = q11EdgeS003G008082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 3 2 q11EdgeS003G008082P00LogH4 q11EdgeS003G008082P00LogH3 q11EdgeS003G008082P00LogH4_exact hBridge32
theorem q11EdgeS003G008082P00LogH2_exact : hsum (q11EdgeS003G008082P00LogY ^ 2) 2 4 = q11EdgeS003G008082P00LogH2 := by
  have hBridge1 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt2 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge6 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge8 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P00LogH2 = N3.frac (3275566483114585452976090855575315453602629968119846004918695188077744992) (16322122098582650584844075462537927642585496939374725260218732093557084585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P00LogH3 = N3.frac (1342398094026388655779350579011100562617044326535) (9361985993266711074550684568919263723470165269437) := rfl
  have hInt19 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9361985993266711074550684568919263723470165269437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3264424419716530116968815092507585528517099387874945052043746418711416917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1660023721374012474489 : Int) * (1342398094026388655779350579011100562617044326535 : Int) * (3264424419716530116968815092507585528517099387874945052043746418711416917 : Int) = (2228412679611067201455152613545985017106116048980190574989753873265615 : Int) * 348689308236986893010041 * 9361985993266711074550684568919263723470165269437 := rfl
  have hBridge23 : ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH3) = N3.frac (2228412679611067201455152613545985017106116048980190574989753873265615) (3264424419716530116968815092507585528517099387874945052043746418711416917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3264424419716530116968815092507585528517099387874945052043746418711416917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16322122098582650584844075462537927642585496939374725260218732093557084585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3264424419716530116968815092507585528517099387874945052043746418711416917 + (2228412679611067201455152613545985017106116048980190574989753873265615 : Int) * 5) * (16322122098582650584844075462537927642585496939374725260218732093557084585 : Int) = (3275566483114585452976090855575315453602629968119846004918695188077744992 : Int) * 5 * 3264424419716530116968815092507585528517099387874945052043746418711416917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH3)) = N3.frac (3275566483114585452976090855575315453602629968119846004918695188077744992) (16322122098582650584844075462537927642585496939374725260218732093557084585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16322122098582650584844075462537927642585496939374725260218732093557084585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16322122098582650584844075462537927642585496939374725260218732093557084585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3275566483114585452976090855575315453602629968119846004918695188077744992 : Int) * 16322122098582650584844075462537927642585496939374725260218732093557084585 = (3275566483114585452976090855575315453602629968119846004918695188077744992 : Int) * 16322122098582650584844075462537927642585496939374725260218732093557084585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH3)) = q11EdgeS003G008082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 2 3 q11EdgeS003G008082P00LogH3 q11EdgeS003G008082P00LogH2 q11EdgeS003G008082P00LogH3_exact hBridge32
theorem q11EdgeS003G008082P00LogH1_exact : hsum (q11EdgeS003G008082P00LogY ^ 2) 1 5 = q11EdgeS003G008082P00LogH1 := by
  have hBridge1 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt2 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge6 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge8 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P00LogH1 = N3.frac (5707662017703144798324882729352132359629887135549904939387796641683287143424829412552058233845249) (17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P00LogH2 = N3.frac (3275566483114585452976090855575315453602629968119846004918695188077744992) (16322122098582650584844075462537927642585496939374725260218732093557084585) := rfl
  have hInt19 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16322122098582650584844075462537927642585496939374725260218732093557084585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5691349463514421216708708454730828641294028987021185641658416099255926518030452262888751091317985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1660023721374012474489 : Int) * (3275566483114585452976090855575315453602629968119846004918695188077744992 : Int) * (5691349463514421216708708454730828641294028987021185641658416099255926518030452262888751091317985 : Int) = (5437518062907860538724758207101239445286049509573099243126847475786875131459049887769047509088 : Int) * 348689308236986893010041 * 16322122098582650584844075462537927642585496939374725260218732093557084585 := rfl
  have hBridge23 : ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH2) = N3.frac (5437518062907860538724758207101239445286049509573099243126847475786875131459049887769047509088) (5691349463514421216708708454730828641294028987021185641658416099255926518030452262888751091317985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5691349463514421216708708454730828641294028987021185641658416099255926518030452262888751091317985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5691349463514421216708708454730828641294028987021185641658416099255926518030452262888751091317985 + (5437518062907860538724758207101239445286049509573099243126847475786875131459049887769047509088 : Int) * 3) * (17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955 : Int) = (5707662017703144798324882729352132359629887135549904939387796641683287143424829412552058233845249 : Int) * 3 * 5691349463514421216708708454730828641294028987021185641658416099255926518030452262888751091317985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH2)) = N3.frac (5707662017703144798324882729352132359629887135549904939387796641683287143424829412552058233845249) (17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5707662017703144798324882729352132359629887135549904939387796641683287143424829412552058233845249 : Int) * 17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955 = (5707662017703144798324882729352132359629887135549904939387796641683287143424829412552058233845249 : Int) * 17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH2)) = q11EdgeS003G008082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 1 4 q11EdgeS003G008082P00LogH2 q11EdgeS003G008082P00LogH1 q11EdgeS003G008082P00LogH2_exact hBridge32
theorem q11EdgeS003G008082P00LogH0_exact : hsum (q11EdgeS003G008082P00LogY ^ 2) 0 6 = q11EdgeS003G008082P00LogH0 := by
  have hBridge1 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt2 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge6 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge8 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P00LogH0 = N3.frac (1987670992148780901499425672826575545009411913466400351907545743393543305299310061308007735853717021864428495741191004972) (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P00LogH1 = N3.frac (5707662017703144798324882729352132359629887135549904939387796641683287143424829412552058233845249) (17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955) := rfl
  have hInt19 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1660023721374012474489 : Int) * (5707662017703144798324882729352132359629887135549904939387796641683287143424829412552058233845249 : Int) * (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 : Int) = (3158284780990893032101699368508773643554348840406469704815205916415849136688345437320917503435927306574005862662117587 : Int) * 348689308236986893010041 * 17074048390543263650126125364192485923882086961063556924975248297767779554091356788666253273953955 := rfl
  have hBridge23 : ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH1) = N3.frac (3158284780990893032101699368508773643554348840406469704815205916415849136688345437320917503435927306574005862662117587) (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 + (3158284780990893032101699368508773643554348840406469704815205916415849136688345437320917503435927306574005862662117587 : Int) * 1) * (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 : Int) = (1987670992148780901499425672826575545009411913466400351907545743393543305299310061308007735853717021864428495741191004972 : Int) * 1 * 1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH1)) = N3.frac (1987670992148780901499425672826575545009411913466400351907545743393543305299310061308007735853717021864428495741191004972) (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1987670992148780901499425672826575545009411913466400351907545743393543305299310061308007735853717021864428495741191004972 : Int) * 1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 = (1987670992148780901499425672826575545009411913466400351907545743393543305299310061308007735853717021864428495741191004972 : Int) * 1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P00LogY ^ 2) * q11EdgeS003G008082P00LogH1)) = q11EdgeS003G008082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 0 5 q11EdgeS003G008082P00LogH1 q11EdgeS003G008082P00LogH0 q11EdgeS003G008082P00LogH1_exact hBridge32
theorem q11EdgeS003G008082P00LogP0_exact : (q11EdgeS003G008082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P00LogP0 := by
  have hBridge1 : q11EdgeS003G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082P00LogP1_exact : (q11EdgeS003G008082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P00LogP1 := by
  have hBridge1 : q11EdgeS003G008082P00LogP1 = N3.frac (1660023721374012474489) (348689308236986893010041) := rfl
  have hBridge2 : q11EdgeS003G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt4 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge8 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge10 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1660023721374012474489 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 1 * 348689308236986893010041 := rfl
  have hBridge15 : (q11EdgeS003G008082P00LogP0 * (q11EdgeS003G008082P00LogY ^ 2)) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1660023721374012474489 : Int) * 348689308236986893010041 = (1660023721374012474489 : Int) * 348689308236986893010041 := rfl
  have hBridge19 : (q11EdgeS003G008082P00LogP0 * (q11EdgeS003G008082P00LogY ^ 2)) = q11EdgeS003G008082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 0 q11EdgeS003G008082P00LogP0 q11EdgeS003G008082P00LogP1 q11EdgeS003G008082P00LogP0_exact hBridge19
theorem q11EdgeS003G008082P00LogP2_exact : (q11EdgeS003G008082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P00LogP2 := by
  have hBridge1 : q11EdgeS003G008082P00LogP2 = N3.frac (2755678755524425000343180038211384875811121) (121584233678788455513645254141808619785326821681) := rfl
  have hBridge2 : q11EdgeS003G008082P00LogP1 = N3.frac (1660023721374012474489) (348689308236986893010041) := rfl
  have hBridge3 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt4 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge8 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge10 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge9.trans hBridge8
  have hInt11 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121584233678788455513645254141808619785326821681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1660023721374012474489 : Int) * (1660023721374012474489 : Int) * (121584233678788455513645254141808619785326821681 : Int) = (2755678755524425000343180038211384875811121 : Int) * 348689308236986893010041 * 348689308236986893010041 := rfl
  have hBridge15 : (q11EdgeS003G008082P00LogP1 * (q11EdgeS003G008082P00LogY ^ 2)) = N3.frac (2755678755524425000343180038211384875811121) (121584233678788455513645254141808619785326821681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121584233678788455513645254141808619785326821681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121584233678788455513645254141808619785326821681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2755678755524425000343180038211384875811121 : Int) * 121584233678788455513645254141808619785326821681 = (2755678755524425000343180038211384875811121 : Int) * 121584233678788455513645254141808619785326821681 := rfl
  have hBridge19 : (q11EdgeS003G008082P00LogP1 * (q11EdgeS003G008082P00LogY ^ 2)) = q11EdgeS003G008082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 1 q11EdgeS003G008082P00LogP1 q11EdgeS003G008082P00LogP2 q11EdgeS003G008082P00LogP1_exact hBridge19
theorem q11EdgeS003G008082P00LogP3_exact : (q11EdgeS003G008082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P00LogP3 := by
  have hBridge1 : q11EdgeS003G008082P00LogP3 = N3.frac (4574492102656963525705570277261832746393769606654908326194992169) (42395122333980910609984611591007604266455836206168117559009693749498921) := rfl
  have hBridge2 : q11EdgeS003G008082P00LogP2 = N3.frac (2755678755524425000343180038211384875811121) (121584233678788455513645254141808619785326821681) := rfl
  have hBridge3 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt4 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge8 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge10 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge9.trans hBridge8
  have hInt11 : (121584233678788455513645254141808619785326821681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42395122333980910609984611591007604266455836206168117559009693749498921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2755678755524425000343180038211384875811121 : Int) * (1660023721374012474489 : Int) * (42395122333980910609984611591007604266455836206168117559009693749498921 : Int) = (4574492102656963525705570277261832746393769606654908326194992169 : Int) * 121584233678788455513645254141808619785326821681 * 348689308236986893010041 := rfl
  have hBridge15 : (q11EdgeS003G008082P00LogP2 * (q11EdgeS003G008082P00LogY ^ 2)) = N3.frac (4574492102656963525705570277261832746393769606654908326194992169) (42395122333980910609984611591007604266455836206168117559009693749498921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42395122333980910609984611591007604266455836206168117559009693749498921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42395122333980910609984611591007604266455836206168117559009693749498921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4574492102656963525705570277261832746393769606654908326194992169 : Int) * 42395122333980910609984611591007604266455836206168117559009693749498921 = (4574492102656963525705570277261832746393769606654908326194992169 : Int) * 42395122333980910609984611591007604266455836206168117559009693749498921 := rfl
  have hBridge19 : (q11EdgeS003G008082P00LogP2 * (q11EdgeS003G008082P00LogY ^ 2)) = q11EdgeS003G008082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 2 q11EdgeS003G008082P00LogP2 q11EdgeS003G008082P00LogP3 q11EdgeS003G008082P00LogP2_exact hBridge19
theorem q11EdgeS003G008082P00LogP4_exact : (q11EdgeS003G008082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P00LogP4 := by
  have hBridge1 : q11EdgeS003G008082P00LogP4 = N3.frac (7593765403648643689348159461863347385997822630489971844321655136926879048047667276641) (14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761) := rfl
  have hBridge2 : q11EdgeS003G008082P00LogP3 = N3.frac (4574492102656963525705570277261832746393769606654908326194992169) (42395122333980910609984611591007604266455836206168117559009693749498921) := rfl
  have hBridge3 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt4 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge8 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge10 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge9.trans hBridge8
  have hInt11 : (42395122333980910609984611591007604266455836206168117559009693749498921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4574492102656963525705570277261832746393769606654908326194992169 : Int) * (1660023721374012474489 : Int) * (14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761 : Int) = (7593765403648643689348159461863347385997822630489971844321655136926879048047667276641 : Int) * 42395122333980910609984611591007604266455836206168117559009693749498921 * 348689308236986893010041 := rfl
  have hBridge15 : (q11EdgeS003G008082P00LogP3 * (q11EdgeS003G008082P00LogY ^ 2)) = N3.frac (7593765403648643689348159461863347385997822630489971844321655136926879048047667276641) (14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7593765403648643689348159461863347385997822630489971844321655136926879048047667276641 : Int) * 14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761 = (7593765403648643689348159461863347385997822630489971844321655136926879048047667276641 : Int) * 14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761 := rfl
  have hBridge19 : (q11EdgeS003G008082P00LogP3 * (q11EdgeS003G008082P00LogY ^ 2)) = q11EdgeS003G008082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 3 q11EdgeS003G008082P00LogP3 q11EdgeS003G008082P00LogP4 q11EdgeS003G008082P00LogP3_exact hBridge19
theorem q11EdgeS003G008082P00LogP5_exact : (q11EdgeS003G008082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P00LogP5 := by
  have hBridge1 : q11EdgeS003G008082P00LogP5 = N3.frac (12605830704606051463102488869765530852988998003573626586591744149274803583667146569755845963721652118111449) (5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201) := rfl
  have hBridge2 : q11EdgeS003G008082P00LogP4 = N3.frac (7593765403648643689348159461863347385997822630489971844321655136926879048047667276641) (14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761) := rfl
  have hBridge3 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt4 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge8 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge10 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge9.trans hBridge8
  have hInt11 : (14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7593765403648643689348159461863347385997822630489971844321655136926879048047667276641 : Int) * (1660023721374012474489 : Int) * (5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201 : Int) = (12605830704606051463102488869765530852988998003573626586591744149274803583667146569755845963721652118111449 : Int) * 14782725879258236926516125856443710756607867498756326341969911946119289657221953929581171665761 * 348689308236986893010041 := rfl
  have hBridge15 : (q11EdgeS003G008082P00LogP4 * (q11EdgeS003G008082P00LogY ^ 2)) = N3.frac (12605830704606051463102488869765530852988998003573626586591744149274803583667146569755845963721652118111449) (5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12605830704606051463102488869765530852988998003573626586591744149274803583667146569755845963721652118111449 : Int) * 5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201 = (12605830704606051463102488869765530852988998003573626586591744149274803583667146569755845963721652118111449 : Int) * 5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201 := rfl
  have hBridge19 : (q11EdgeS003G008082P00LogP4 * (q11EdgeS003G008082P00LogY ^ 2)) = q11EdgeS003G008082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 4 q11EdgeS003G008082P00LogP4 q11EdgeS003G008082P00LogP5 q11EdgeS003G008082P00LogP4_exact hBridge19
theorem q11EdgeS003G008082P00LogP6_exact : (q11EdgeS003G008082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P00LogP6 := by
  have hBridge1 : q11EdgeS003G008082P00LogP6 = N3.frac (20925977997270927323716011495587901667314687489518952928947808775109995754591928957365279911688280154839957094003820133971324561) (1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241) := rfl
  have hBridge2 : q11EdgeS003G008082P00LogP5 = N3.frac (12605830704606051463102488869765530852988998003573626586591744149274803583667146569755845963721652118111449) (5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201) := rfl
  have hBridge3 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hInt4 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge8 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge10 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge9.trans hBridge8
  have hInt11 : (5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12605830704606051463102488869765530852988998003573626586591744149274803583667146569755845963721652118111449 : Int) * (1660023721374012474489 : Int) * (1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241 : Int) = (20925977997270927323716011495587901667314687489518952928947808775109995754591928957365279911688280154839957094003820133971324561 : Int) * 5154578460695558463551490840150822782768461206820763330396702694745785600422394067196589138572158687163258415268906201 * 348689308236986893010041 := rfl
  have hBridge15 : (q11EdgeS003G008082P00LogP5 * (q11EdgeS003G008082P00LogY ^ 2)) = N3.frac (20925977997270927323716011495587901667314687489518952928947808775109995754591928957365279911688280154839957094003820133971324561) (1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20925977997270927323716011495587901667314687489518952928947808775109995754591928957365279911688280154839957094003820133971324561 : Int) * 1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241 = (20925977997270927323716011495587901667314687489518952928947808775109995754591928957365279911688280154839957094003820133971324561 : Int) * 1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241 := rfl
  have hBridge19 : (q11EdgeS003G008082P00LogP5 * (q11EdgeS003G008082P00LogY ^ 2)) = q11EdgeS003G008082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00LogY ^ 2) 5 q11EdgeS003G008082P00LogP5 q11EdgeS003G008082P00LogP6 q11EdgeS003G008082P00LogP5_exact hBridge19
def q11EdgeS003G008082P00LogPositive : QI := ⟨((1676216911599 : Rat) / 1099511627776), ((1676216911601 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P00LogPositive_exact : logPos q11EdgeS003G008082P00LogArgument q11EdgeS003G008082P00LogK = q11EdgeS003G008082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082P00LogArgument q11EdgeS003G008082P00LogK q11EdgeS003G008082P00LogDown q11EdgeS003G008082P00LogUp q11EdgeS003G008082P00LogY q11EdgeS003G008082P00LogH0 q11EdgeS003G008082P00LogP6 q11EdgeS003G008082P00LogPositive
    q11EdgeS003G008082P00LogDown_exact q11EdgeS003G008082P00LogUp_exact q11EdgeS003G008082P00LogY_exact q11EdgeS003G008082P00LogH0_exact q11EdgeS003G008082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P00LogDown = N3.frac (315621295627) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G008082P00LogUp = N3.frac (1262485182509) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082P00LogY = N3.frac (40743388683) (590499202571) := rfl
  have hBridge7 : q11EdgeS003G008082P00LogH0 = N3.frac (1987670992148780901499425672826575545009411913466400351907545743393543305299310061308007735853717021864428495741191004972) (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385) := rfl
  have hBridge8 : q11EdgeS003G008082P00LogP6 = N3.frac (20925977997270927323716011495587901667314687489518952928947808775109995754591928957365279911688280154839957094003820133971324561) (1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (315621295627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315621295626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (590499202571 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590499202570 rfl
  have hInt15 : (0 : Int) * 590499202571 ≤ (40743388683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40743388683 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G008082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40743388683 : Int) * (1987670992148780901499425672826575545009411913466400351907545743393543305299310061308007735853717021864428495741191004972 : Int) * (1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 : Int) = (80984451807042021634398237689241958682181030483612311398657116703685314320402323479604718562258787452115619533644355288917581531876 : Int) * 590499202571 * 1984512707367790008467323973458066771365857564625993882202730537477127456162621715870686818350281094557854489878528887385 := rfl
  have hBridge21 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0) = N3.frac (80984451807042021634398237689241958682181030483612311398657116703685314320402323479604718562258787452115619533644355288917581531876) (1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (80984451807042021634398237689241958682181030483612311398657116703685314320402323479604718562258787452115619533644355288917581531876 : Int) * (1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 : Int) = (161968903614084043268796475378483917364362060967224622797314233407370628640804646959209437124517574904231239067288710577835163063752 : Int) * 1 * 1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) = N3.frac (161968903614084043268796475378483917364362060967224622797314233407370628640804646959209437124517574904231239067288710577835163063752) (1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1061331614593508159430356739153870652320991101190008367289645047475448716763234686603829258358448364842668431511500035196653011009842410087977468709463611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40743388683 : Int) * (20925977997270927323716011495587901667314687489518952928947808775109995754591928957365279911688280154839957094003820133971324561 : Int) * (1061331614593508159430356739153870652320991101190008367289645047475448716763234686603829258358448364842668431511500035196653011009842410087977468709463611 : Int) = (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163 : Int) * 590499202571 * 1797346397713207013506032704921294674011992724639042817065062856649377530600693541040269257509436259669628354959474178112087025831138580164241 := rfl
  have hBridge31 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) = N3.frac (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163) (1061331614593508159430356739153870652320991101190008367289645047475448716763234686603829258358448364842668431511500035196653011009842410087977468709463611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (590499202571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (40743388683 : Int) * (40743388683 : Int) * (348689308236986893010041 : Int) = (1660023721374012474489 : Int) * 590499202571 * 590499202571 := rfl
  have hBridge36 : (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) = N3.frac (1660023721374012474489) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G008082P00LogY ^ 2) = (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogY) := pow_two q11EdgeS003G008082P00LogY
  have hBridge38 : (q11EdgeS003G008082P00LogY ^ 2) = N3.frac (1660023721374012474489) (348689308236986893010041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 348689308236986893010041 - (1660023721374012474489 : Int) * 1) * (348689308236986893010041 : Int) = (347029284515612880535552 : Int) * 1 * 348689308236986893010041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2)) = N3.frac (347029284515612880535552) (348689308236986893010041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1061331614593508159430356739153870652320991101190008367289645047475448716763234686603829258358448364842668431511500035196653011009842410087977468709463611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (348689308236986893010041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1056278876769749101287277713700504637444453044402094598333581294028018128063261396399154084239098364551836222178271838802312863042635154683139895530094592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (347029284515612880535552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163 : Int) * 348689308236986893010041 * (1056278876769749101287277713700504637444453044402094598333581294028018128063261396399154084239098364551836222178271838802312863042635154683139895530094592 : Int) = (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163 : Int) * 1061331614593508159430356739153870652320991101190008367289645047475448716763234686603829258358448364842668431511500035196653011009842410087977468709463611 * (347029284515612880535552 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))) = N3.frac (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163) (1056278876769749101287277713700504637444453044402094598333581294028018128063261396399154084239098364551836222178271838802312863042635154683139895530094592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1056278876769749101287277713700504637444453044402094598333581294028018128063261396399154084239098364551836222178271838802312863042635154683139895530094592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (528139438384874550643638856850252318722226522201047299166790647014009064031630698199577042119549182275918111089135919401156431521317577341569947765047296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163 : Int) * (528139438384874550643638856850252318722226522201047299166790647014009064031630698199577042119549182275918111089135919401156431521317577341569947765047296 : Int) = (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163 : Int) * 1 * 1056278876769749101287277713700504637444453044402094598333581294028018128063261396399154084239098364551836222178271838802312863042635154683139895530094592 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2)))) = N3.frac (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163) (528139438384874550643638856850252318722226522201047299166790647014009064031630698199577042119549182275918111089135919401156431521317577341569947765047296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G008082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G008082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G008082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G008082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1262485182509 : Int) * 274877906944 - (315621295627 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G008082P00LogUp - q11EdgeS003G008082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1262485182508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (315621295627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1262485182508 : Int) = (1 : Int) * 1099511627776 * (315621295627 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G008082P00LogUp - q11EdgeS003G008082P00LogDown) / q11EdgeS003G008082P00LogDown) = N3.frac (1) (1262485182508) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (528139438384874550643638856850252318722226522201047299166790647014009064031630698199577042119549182275918111089135919401156431521317577341569947765047296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((161968903614084043268796475378483917364362060967224622797314233407370628640804646959209437124517574904231239067288710577835163063752 : Int) * 528139438384874550643638856850252318722226522201047299166790647014009064031630698199577042119549182275918111089135919401156431521317577341569947765047296 - (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163 : Int) * 1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835) * (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 : Int) = (2554906942498781559213276110987845298543899720538436205982445866855453266269712872772429981668919943915895639366590166865040521550009409914393927092012527 : Int) * 1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 * 528139438384874550643638856850252318722226522201047299166790647014009064031630698199577042119549182275918111089135919401156431521317577341569947765047296 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))))) = N3.frac (2554906942498781559213276110987845298543899720538436205982445866855453266269712872772429981668919943915895639366590166865040521550009409914393927092012527) (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G008082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2554906942498781559213276110987845298543899720538436205982445866855453266269712872772429981668919943915895639366590166865040521550009409914393927092012527 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360) * (1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 : Int) = (2687491639006423388138141756056008760778931164586981529417028753067303881792609748398167079144768281964992682305771014923819423373982277959245047859338371379959593233599 : Int) * 18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))))) + ((q11EdgeS003G008082P00LogK : Rat) * L2.lo)) = N3.frac (2687491639006423388138141756056008760778931164586981529417028753067303881792609748398167079144768281964992682305771014923819423373982277959245047859338371379959593233599) (1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (528139438384874550643638856850252318722226522201047299166790647014009064031630698199577042119549182275918111089135919401156431521317577341569947765047296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((161968903614084043268796475378483917364362060967224622797314233407370628640804646959209437124517574904231239067288710577835163063752 : Int) * 528139438384874550643638856850252318722226522201047299166790647014009064031630698199577042119549182275918111089135919401156431521317577341569947765047296 + (852595255114715305206006420275234017223786069260148187879301855145464693107818843564656535051007513084439795540040812405214808965167343163 : Int) * 1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835) * (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 : Int) = (2554906942498841240881134141059209718993318986919641871007294077228604817399573055300947528987969469873349209892506077650728324406877774951021488806033937 : Int) * 1171853171192696276410536144237299597798811468407217485299036891339033993015757882918368301189922116090110124097923298655430361466835 * 528139438384874550643638856850252318722226522201047299166790647014009064031630698199577042119549182275918111089135919401156431521317577341569947765047296 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))))) = N3.frac (2554906942498841240881134141059209718993318986919641871007294077228604817399573055300947528987969469873349209892506077650728324406877774951021488806033937) (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1262485182508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2554906942498841240881134141059209718993318986919641871007294077228604817399573055300947528987969469873349209892506077650728324406877774951021488806033937 : Int) * 1262485182508 + (1 : Int) * 18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360) * (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 : Int) = (2554906942513482902105822198721011112474992123314986885827595855584150196973678238277631085409172637557112972433289025642114744971943998006455714009315857 : Int) * 18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 * 1262485182508 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))))) + ((q11EdgeS003G008082P00LogUp - q11EdgeS003G008082P00LogDown) / q11EdgeS003G008082P00LogDown)) = N3.frac (2554906942513482902105822198721011112474992123314986885827595855584150196973678238277631085409172637557112972433289025642114744971943998006455714009315857) (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G008082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2554906942513482902105822198721011112474992123314986885827595855584150196973678238277631085409172637557112972433289025642114744971943998006455714009315857 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360) * (1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 : Int) = (2687491639007825417454997744407840867605345952142301157384453703217104205435878401390051476481963377267115535204851987741849636844267131174476250664265773915771007603521 : Int) * 18484880343470609272527359989758831155277928277036655470837672645490317241107074436985196474184221379657133888119757179040475103246115206954948171776655360 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))))) + ((q11EdgeS003G008082P00LogUp - q11EdgeS003G008082P00LogDown) / q11EdgeS003G008082P00LogDown)) + ((q11EdgeS003G008082P00LogK : Rat) * L2.hi)) = N3.frac (2687491639007825417454997744407840867605345952142301157384453703217104205435878401390051476481963377267115535204851987741849636844267131174476250664265773915771007603521) (1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1676216911599 : Int) * 1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 ≤ (2687491639006423388138141756056008760778931164586981529417028753067303881792609748398167079144768281964992682305771014923819423373982277959245047859338371379959593233599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 639143454616053484303952067120664972071337655158975757317724447816540054159438372127406976501422516747127489527526471738529814745444085161233595092183741381271904845824 rfl
  have hInt114 : (2687491639006423388138141756056008760778931164586981529417028753067303881792609748398167079144768281964992682305771014923819423373982277959245047859338371379959593233599 : Int) * 1099511627776 < ((1676216911599 : Int)+1) * 1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123712107925012616057620197527661058209531664474189170244767221408229275017185395437862157465425988240315851548347587847086783693402045873135699243816258618728095154175 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))))) + ((q11EdgeS003G008082P00LogK : Rat) * L2.lo))) = N3.frac (1676216911599) 1099511627776 := root129_rdn_cert (1676216911599 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1676216911601 : Int)-1) * 1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 < (2687491639007825417454997744407840867605345952142301157384453703217104205435878401390051476481963377267115535204851987741849636844267131174476250664265773915771007603521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417835428440988411238594971043183480897180129951952072077841668973706121364520838398277028255122511157205226033662266814573981382685026358969656413782088215047538999295 rfl
  have hInt118 : (2687491639007825417454997744407840867605345952142301157384453703217104205435878401390051476481963377267115535204851987741849636844267131174476250664265773915771007603521 : Int) * 1099511627776 ≤ (1676216911601 : Int) * 1762855562541066100361572264648326030280869319633164927562491669224769329176623767565269133966848504987443341075874059585616598438846131034369294336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1345020134100077689122977293605142549383689189681212855484650000251063207812102929166992105711725993830238115042211792771042617056161104675399637922217911784952461000704 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))))) + ((q11EdgeS003G008082P00LogUp - q11EdgeS003G008082P00LogDown) / q11EdgeS003G008082P00LogDown)) + ((q11EdgeS003G008082P00LogK : Rat) * L2.hi))) = N3.frac (1676216911601) 1099511627776 := root129_rup_cert (1676216911601 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G008082P00LogPositive.lo = N3.frac (1676216911599) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G008082P00LogPositive.hi = N3.frac (1676216911601) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1676216911599 : Int) * 1099511627776 = (1676216911599 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))))) + ((q11EdgeS003G008082P00LogK : Rat) * L2.lo))) = q11EdgeS003G008082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1676216911601 : Int) * 1099511627776 = (1676216911601 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P00LogY * q11EdgeS003G008082P00LogP6) / ((1 : Rat) - (q11EdgeS003G008082P00LogY ^ 2))))) + ((q11EdgeS003G008082P00LogUp - q11EdgeS003G008082P00LogDown) / q11EdgeS003G008082P00LogDown)) + ((q11EdgeS003G008082P00LogK : Rat) * L2.hi))) = q11EdgeS003G008082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G008082P00LogValue : QI := ⟨((1676216911599 : Rat) / 1099511627776), ((1676216911601 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P00LogValue_exact : logI q11EdgeS003G008082P00LogArgument = q11EdgeS003G008082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082P00LogArgument q11EdgeS003G008082P00LogK q11EdgeS003G008082P00LogPositive q11EdgeS003G008082P00LogValue q11EdgeS003G008082P00LogK_exact q11EdgeS003G008082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P00LogArgument = N3.frac (1874114671555019607003235466730721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (1874114671555019607003235466730721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1874114671555019607003235466730720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P00LogPositive.lo = N3.frac (1676216911599) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G008082P00LogPositive.hi = N3.frac (1676216911601) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G008082P00LogValue.lo = N3.frac (1676216911599) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G008082P00LogValue.hi = N3.frac (1676216911601) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1676216911599 : Int) * 1099511627776 = (1676216911599 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G008082P00LogPositive.lo = q11EdgeS003G008082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1676216911601 : Int) * 1099511627776 = (1676216911601 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G008082P00LogPositive.hi = q11EdgeS003G008082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082P00AtanMagnitude : Rat := ((43047895154471439 : Rat) / 4581854900000000)
def q11EdgeS003G008082P00AtanReduced : Rat := ((4581854900000000 : Rat) / 43047895154471439)
def q11EdgeS003G008082P00AtanRatio : Rat := ((4581854900000000 : Rat) / 43047895154471439)
def q11EdgeS003G008082P00AtanDown : Rat := ((58513926421 : Rat) / 549755813888)
def q11EdgeS003G008082P00AtanUp : Rat := ((117027852843 : Rat) / 1099511627776)
def q11EdgeS003G008082P00AtanIndex : Nat := 0
theorem q11EdgeS003G008082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082P00AtanArgument = q11EdgeS003G008082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082P00AtanArgument = N3.frac (43047895154471439) (4581854900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (0 : Int) * 4581854900000000 ≤ (43047895154471439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43047895154471439 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082P00AtanMagnitude = N3.frac (43047895154471439) (4581854900000000) := rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43047895154471439 : Int) * 4581854900000000 = (43047895154471439 : Int) * 4581854900000000 := rfl
  have hBridge11 : q11EdgeS003G008082P00AtanArgument = q11EdgeS003G008082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082P00AtanMagnitude = q11EdgeS003G008082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G008082P00AtanMagnitude = N3.frac (43047895154471439) (4581854900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (1 : Int) * 4581854900000000 < (43047895154471439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38466040254471438 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4581854900000000 * (43047895154471439 : Int) = (4581854900000000 : Int) * 1 * (43047895154471439 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082P00AtanMagnitude) = N3.frac (4581854900000000) (43047895154471439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082P00AtanReduced = N3.frac (4581854900000000) (43047895154471439) := rfl
  have hInt14 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4581854900000000 : Int) * 43047895154471439 = (4581854900000000 : Int) * 43047895154471439 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082P00AtanMagnitude) = q11EdgeS003G008082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082P00AtanIndex_exact : atIdx q11EdgeS003G008082P00AtanReduced = q11EdgeS003G008082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G008082P00AtanReduced = N3.frac (4581854900000000) (43047895154471439) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (43047895154471439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43047895154471438 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4581854900000000 : Int) * 8 < (1 : Int) * 43047895154471439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6393055954471438 rfl
  have hBridge13 : q11EdgeS003G008082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G008082P00AtanIndex]
theorem q11EdgeS003G008082P00AtanRatio_exact : (q11EdgeS003G008082P00AtanReduced - (q11EdgeS003G008082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082P00AtanReduced * ((q11EdgeS003G008082P00AtanIndex : Rat) / 4)) = q11EdgeS003G008082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G008082P00AtanReduced = N3.frac (4581854900000000) (43047895154471439) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G008082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G008082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4581854900000000 : Int) * 1 - (0 : Int) * 43047895154471439) * (43047895154471439 : Int) = (4581854900000000 : Int) * 43047895154471439 * 1 := rfl
  have hBridge16 : (q11EdgeS003G008082P00AtanReduced - ((q11EdgeS003G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4581854900000000) (43047895154471439) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4581854900000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 43047895154471439 * 1 := rfl
  have hBridge22 : (q11EdgeS003G008082P00AtanReduced * ((q11EdgeS003G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082P00AtanReduced * ((q11EdgeS003G008082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4581854900000000 : Int) * 1 * (43047895154471439 : Int) = (4581854900000000 : Int) * 43047895154471439 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P00AtanReduced - ((q11EdgeS003G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P00AtanReduced * ((q11EdgeS003G008082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4581854900000000) (43047895154471439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082P00AtanRatio = N3.frac (4581854900000000) (43047895154471439) := rfl
  have hInt35 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (43047895154471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4581854900000000 : Int) * 43047895154471439 = (4581854900000000 : Int) * 43047895154471439 := rfl
  have hBridge38 : ((q11EdgeS003G008082P00AtanReduced - ((q11EdgeS003G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P00AtanReduced * ((q11EdgeS003G008082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082P00AtanDown_exact : rdn q11EdgeS003G008082P00AtanRatio = q11EdgeS003G008082P00AtanDown := by
  have hBridge1 : q11EdgeS003G008082P00AtanRatio = N3.frac (4581854900000000) (43047895154471439) := rfl
  have hInt2 : 0 < (43047895154471439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117027852842 : Int) * 43047895154471439 ≤ (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37113280816020362 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 < ((117027852842 : Int)+1) * 43047895154471439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5934614338451076 rfl
  have hBridge5 : (rdn q11EdgeS003G008082P00AtanRatio) = N3.frac (117027852842) 1099511627776 := root129_rdn_cert (117027852842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117027852842 : Int) * 549755813888 = (58513926421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082P00AtanRatio) = q11EdgeS003G008082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082P00AtanUp_exact : rup q11EdgeS003G008082P00AtanRatio = q11EdgeS003G008082P00AtanUp := by
  have hBridge1 : q11EdgeS003G008082P00AtanRatio = N3.frac (4581854900000000) (43047895154471439) := rfl
  have hInt2 : 0 < (43047895154471439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117027852843 : Int)-1) * 43047895154471439 < (4581854900000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37113280816020361 rfl
  have hInt4 : (4581854900000000 : Int) * 1099511627776 ≤ (117027852843 : Int) * 43047895154471439 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5934614338451077 rfl
  have hBridge5 : (rup q11EdgeS003G008082P00AtanRatio) = N3.frac (117027852843) 1099511627776 := root129_rup_cert (117027852843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P00AtanUp = N3.frac (117027852843) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117027852843 : Int) * 1099511627776 = (117027852843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082P00AtanRatio) = q11EdgeS003G008082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082P00AtanH0 : Rat := ((8705015540109640509622830719514765302107689745519287294240459674500668067034005501129133250462921716556905820414383863357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G008082P00AtanH1 : Rat := ((9571993753648239198464207398218049480393757551403348282808361281587884714437118095149376417793883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G008082P00AtanH2 : Rat := ((18978180878173878212804139573986271704508719533906165775337455524360163917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G008082P00AtanH3 : Rat := ((8964100010573345970868755546403689203627351023759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G008082P00AtanH4 : Rat := ((3293731087673410413618815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G008082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P00AtanP1 : Rat := ((3423879585202201869241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G008082P00AtanP2 : Rat := ((11722951413964401929327084285894554461916081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G008082P00AtanP3 : Rat := ((40137974024590002371482642734391231704721366281128693524677164521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G008082P00AtanP4 : Rat := ((137427589854169970490139808818285128870280728650158907743979487853108139212213886398561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G008082P00AtanP5 : Rat := ((470535519345233804635040789840365505750531928401887029175991409016531959353897428073963078284871259732562201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G008082P00AtanP6 : Rat := ((1611056958798661752297685527678090321591449319803318565224890292638186469994359337819022348378465205383571664755529075796501159441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G008082P00AtanH6_exact : hsum (-q11EdgeS003G008082P00AtanDown ^ 2) 6 0 = q11EdgeS003G008082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge8 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (-3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082P00AtanH5_exact : hsum (-q11EdgeS003G008082P00AtanDown ^ 2) 5 1 = q11EdgeS003G008082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge8 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (-3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3423879585202201869241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH6)) = q11EdgeS003G008082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P00AtanDown ^ 2) 5 0 q11EdgeS003G008082P00AtanH6 q11EdgeS003G008082P00AtanH5 q11EdgeS003G008082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78cbf3c5bf4c2092 : q11EdgeS003G008082P00AtanH4 = N3.frac (3293731087673410413618815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanH4_exact : hsum (-q11EdgeS003G008082P00AtanDown ^ 2) 4 2 = q11EdgeS003G008082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge8 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (-3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P00AtanH4 = N3.frac (3293731087673410413618815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78cbf3c5bf4c2092
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3423879585202201869241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3423879585202201869241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH5) = N3.frac (-3423879585202201869241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3423879585202201869241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3293731087673410413618815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH5)) = N3.frac (3293731087673410413618815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3293731087673410413618815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3293731087673410413618815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH5)) = q11EdgeS003G008082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P00AtanDown ^ 2) 4 1 q11EdgeS003G008082P00AtanH5 q11EdgeS003G008082P00AtanH4 q11EdgeS003G008082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9060a1a2c33ea0ed : q11EdgeS003G008082P00AtanH3 = N3.frac (8964100010573345970868755546403689203627351023759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanH3_exact : hsum (-q11EdgeS003G008082P00AtanDown ^ 2) 3 3 = q11EdgeS003G008082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge8 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (-3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P00AtanH3 = N3.frac (8964100010573345970868755546403689203627351023759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9060a1a2c33ea0ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P00AtanH4 = N3.frac (3293731087673410413618815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78cbf3c5bf4c2092
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3423879585202201869241 : Int) * (3293731087673410413618815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11277338630230833645220622289758854356247369415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH4) = N3.frac (-11277338630230833645220622289758854356247369415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11277338630230833645220622289758854356247369415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8964100010573345970868755546403689203627351023759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH4)) = N3.frac (8964100010573345970868755546403689203627351023759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8964100010573345970868755546403689203627351023759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8964100010573345970868755546403689203627351023759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH4)) = q11EdgeS003G008082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P00AtanDown ^ 2) 3 2 q11EdgeS003G008082P00AtanH4 q11EdgeS003G008082P00AtanH3 q11EdgeS003G008082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9cb68919849256d : q11EdgeS003G008082P00AtanH2 = N3.frac (18978180878173878212804139573986271704508719533906165775337455524360163917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanH2_exact : hsum (-q11EdgeS003G008082P00AtanDown ^ 2) 2 4 = q11EdgeS003G008082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge8 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (-3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P00AtanH2 = N3.frac (18978180878173878212804139573986271704508719533906165775337455524360163917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c9cb68919849256d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P00AtanH3 = N3.frac (8964100010573345970868755546403689203627351023759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9060a1a2c33ea0ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3423879585202201869241 : Int) * (8964100010573345970868755546403689203627351023759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-30691999025912921193000735249128569937150907390029151114612324802296919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH3) = N3.frac (-30691999025912921193000735249128569937150907390029151114612324802296919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-30691999025912921193000735249128569937150907390029151114612324802296919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18978180878173878212804139573986271704508719533906165775337455524360163917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH3)) = N3.frac (18978180878173878212804139573986271704508719533906165775337455524360163917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18978180878173878212804139573986271704508719533906165775337455524360163917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18978180878173878212804139573986271704508719533906165775337455524360163917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH3)) = q11EdgeS003G008082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P00AtanDown ^ 2) 2 3 q11EdgeS003G008082P00AtanH3 q11EdgeS003G008082P00AtanH2 q11EdgeS003G008082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3036d1ba90346ab3 : q11EdgeS003G008082P00AtanH1 = N3.frac (9571993753648239198464207398218049480393757551403348282808361281587884714437118095149376417793883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanH1_exact : hsum (-q11EdgeS003G008082P00AtanDown ^ 2) 1 5 = q11EdgeS003G008082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge8 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (-3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P00AtanH1 = N3.frac (9571993753648239198464207398218049480393757551403348282808361281587884714437118095149376417793883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3036d1ba90346ab3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P00AtanH2 = N3.frac (18978180878173878212804139573986271704508719533906165775337455524360163917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c9cb68919849256d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3423879585202201869241 : Int) * (18978180878173878212804139573986271704508719533906165775337455524360163917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-64979006073054337341456940164109474161413242822956206601142847453770688987256261399534560376997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH2) = N3.frac (-64979006073054337341456940164109474161413242822956206601142847453770688987256261399534560376997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-64979006073054337341456940164109474161413242822956206601142847453770688987256261399534560376997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9571993753648239198464207398218049480393757551403348282808361281587884714437118095149376417793883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH2)) = N3.frac (9571993753648239198464207398218049480393757551403348282808361281587884714437118095149376417793883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9571993753648239198464207398218049480393757551403348282808361281587884714437118095149376417793883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9571993753648239198464207398218049480393757551403348282808361281587884714437118095149376417793883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH2)) = q11EdgeS003G008082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P00AtanDown ^ 2) 1 4 q11EdgeS003G008082P00AtanH2 q11EdgeS003G008082P00AtanH1 q11EdgeS003G008082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3187265e589eb13d : q11EdgeS003G008082P00AtanH0 = N3.frac (8705015540109640509622830719514765302107689745519287294240459674500668067034005501129133250462921716556905820414383863357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanH0_exact : hsum (-q11EdgeS003G008082P00AtanDown ^ 2) 0 6 = q11EdgeS003G008082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge8 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (-3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P00AtanH0 = N3.frac (8705015540109640509622830719514765302107689745519287294240459674500668067034005501129133250462921716556905820414383863357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3187265e589eb13d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P00AtanH1 = N3.frac (9571993753648239198464207398218049480393757551403348282808361281587884714437118095149376417793883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3036d1ba90346ab3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3423879585202201869241 : Int) * (9571993753648239198464207398218049480393757551403348282808361281587884714437118095149376417793883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-32773354002799200492169213093082495306793235099130158843753870824863193013215924058094434220357175948372002716055652803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH1) = N3.frac (-32773354002799200492169213093082495306793235099130158843753870824863193013215924058094434220357175948372002716055652803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-32773354002799200492169213093082495306793235099130158843753870824863193013215924058094434220357175948372002716055652803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8705015540109640509622830719514765302107689745519287294240459674500668067034005501129133250462921716556905820414383863357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH1)) = N3.frac (8705015540109640509622830719514765302107689745519287294240459674500668067034005501129133250462921716556905820414383863357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8705015540109640509622830719514765302107689745519287294240459674500668067034005501129133250462921716556905820414383863357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8705015540109640509622830719514765302107689745519287294240459674500668067034005501129133250462921716556905820414383863357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P00AtanDown ^ 2)) * q11EdgeS003G008082P00AtanH1)) = q11EdgeS003G008082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P00AtanDown ^ 2) 0 5 q11EdgeS003G008082P00AtanH1 q11EdgeS003G008082P00AtanH0 q11EdgeS003G008082P00AtanH1_exact hBridge33
theorem q11EdgeS003G008082P00AtanP0_exact : (q11EdgeS003G008082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_357a0add0f0ad9cf : q11EdgeS003G008082P00AtanP1 = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanP1_exact : (q11EdgeS003G008082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G008082P00AtanP1 = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_357a0add0f0ad9cf
  have hBridge2 : q11EdgeS003G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge10 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3423879585202201869241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P00AtanP0 * (q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3423879585202201869241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3423879585202201869241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P00AtanP0 * (q11EdgeS003G008082P00AtanDown ^ 2)) = q11EdgeS003G008082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00AtanDown ^ 2) 0 q11EdgeS003G008082P00AtanP0 q11EdgeS003G008082P00AtanP1 q11EdgeS003G008082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4474bf30e4b24b0c : q11EdgeS003G008082P00AtanP2 = N3.frac (11722951413964401929327084285894554461916081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanP2_exact : (q11EdgeS003G008082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G008082P00AtanP2 = N3.frac (11722951413964401929327084285894554461916081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4474bf30e4b24b0c
  have hBridge2 : q11EdgeS003G008082P00AtanP1 = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_357a0add0f0ad9cf
  have hBridge3 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge10 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3423879585202201869241 : Int) * (3423879585202201869241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11722951413964401929327084285894554461916081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P00AtanP1 * (q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (11722951413964401929327084285894554461916081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11722951413964401929327084285894554461916081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11722951413964401929327084285894554461916081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P00AtanP1 * (q11EdgeS003G008082P00AtanDown ^ 2)) = q11EdgeS003G008082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00AtanDown ^ 2) 1 q11EdgeS003G008082P00AtanP1 q11EdgeS003G008082P00AtanP2 q11EdgeS003G008082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9ad306449ce4658c : q11EdgeS003G008082P00AtanP3 = N3.frac (40137974024590002371482642734391231704721366281128693524677164521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanP3_exact : (q11EdgeS003G008082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G008082P00AtanP3 = N3.frac (40137974024590002371482642734391231704721366281128693524677164521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9ad306449ce4658c
  have hBridge2 : q11EdgeS003G008082P00AtanP2 = N3.frac (11722951413964401929327084285894554461916081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4474bf30e4b24b0c
  have hBridge3 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge10 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11722951413964401929327084285894554461916081 : Int) * (3423879585202201869241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (40137974024590002371482642734391231704721366281128693524677164521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P00AtanP2 * (q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (40137974024590002371482642734391231704721366281128693524677164521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40137974024590002371482642734391231704721366281128693524677164521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (40137974024590002371482642734391231704721366281128693524677164521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P00AtanP2 * (q11EdgeS003G008082P00AtanDown ^ 2)) = q11EdgeS003G008082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00AtanDown ^ 2) 2 q11EdgeS003G008082P00AtanP2 q11EdgeS003G008082P00AtanP3 q11EdgeS003G008082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ae15aa3c3ebfd0d : q11EdgeS003G008082P00AtanP4 = N3.frac (137427589854169970490139808818285128870280728650158907743979487853108139212213886398561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanP4_exact : (q11EdgeS003G008082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G008082P00AtanP4 = N3.frac (137427589854169970490139808818285128870280728650158907743979487853108139212213886398561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ae15aa3c3ebfd0d
  have hBridge2 : q11EdgeS003G008082P00AtanP3 = N3.frac (40137974024590002371482642734391231704721366281128693524677164521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9ad306449ce4658c
  have hBridge3 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge10 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40137974024590002371482642734391231704721366281128693524677164521 : Int) * (3423879585202201869241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (137427589854169970490139808818285128870280728650158907743979487853108139212213886398561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P00AtanP3 * (q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (137427589854169970490139808818285128870280728650158907743979487853108139212213886398561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137427589854169970490139808818285128870280728650158907743979487853108139212213886398561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (137427589854169970490139808818285128870280728650158907743979487853108139212213886398561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P00AtanP3 * (q11EdgeS003G008082P00AtanDown ^ 2)) = q11EdgeS003G008082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00AtanDown ^ 2) 3 q11EdgeS003G008082P00AtanP3 q11EdgeS003G008082P00AtanP4 q11EdgeS003G008082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_71f792d0a0b3217b : q11EdgeS003G008082P00AtanP5 = N3.frac (470535519345233804635040789840365505750531928401887029175991409016531959353897428073963078284871259732562201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanP5_exact : (q11EdgeS003G008082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G008082P00AtanP5 = N3.frac (470535519345233804635040789840365505750531928401887029175991409016531959353897428073963078284871259732562201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_71f792d0a0b3217b
  have hBridge2 : q11EdgeS003G008082P00AtanP4 = N3.frac (137427589854169970490139808818285128870280728650158907743979487853108139212213886398561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ae15aa3c3ebfd0d
  have hBridge3 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge10 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137427589854169970490139808818285128870280728650158907743979487853108139212213886398561 : Int) * (3423879585202201869241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (470535519345233804635040789840365505750531928401887029175991409016531959353897428073963078284871259732562201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P00AtanP4 * (q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (470535519345233804635040789840365505750531928401887029175991409016531959353897428073963078284871259732562201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (470535519345233804635040789840365505750531928401887029175991409016531959353897428073963078284871259732562201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (470535519345233804635040789840365505750531928401887029175991409016531959353897428073963078284871259732562201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P00AtanP4 * (q11EdgeS003G008082P00AtanDown ^ 2)) = q11EdgeS003G008082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00AtanDown ^ 2) 4 q11EdgeS003G008082P00AtanP4 q11EdgeS003G008082P00AtanP5 q11EdgeS003G008082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a5ac56e18a41c522 : q11EdgeS003G008082P00AtanP6 = N3.frac (1611056958798661752297685527678090321591449319803318565224890292638186469994359337819022348378465205383571664755529075796501159441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanP6_exact : (q11EdgeS003G008082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G008082P00AtanP6 = N3.frac (1611056958798661752297685527678090321591449319803318565224890292638186469994359337819022348378465205383571664755529075796501159441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a5ac56e18a41c522
  have hBridge2 : q11EdgeS003G008082P00AtanP5 = N3.frac (470535519345233804635040789840365505750531928401887029175991409016531959353897428073963078284871259732562201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_71f792d0a0b3217b
  have hBridge3 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58513926421 : Int) * (58513926421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3423879585202201869241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P00AtanDown ^ 2) = (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanDown) := pow_two q11EdgeS003G008082P00AtanDown
  have hBridge10 : (q11EdgeS003G008082P00AtanDown ^ 2) = N3.frac (3423879585202201869241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (470535519345233804635040789840365505750531928401887029175991409016531959353897428073963078284871259732562201 : Int) * (3423879585202201869241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1611056958798661752297685527678090321591449319803318565224890292638186469994359337819022348378465205383571664755529075796501159441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P00AtanP5 * (q11EdgeS003G008082P00AtanDown ^ 2)) = N3.frac (1611056958798661752297685527678090321591449319803318565224890292638186469994359337819022348378465205383571664755529075796501159441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1611056958798661752297685527678090321591449319803318565224890292638186469994359337819022348378465205383571664755529075796501159441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1611056958798661752297685527678090321591449319803318565224890292638186469994359337819022348378465205383571664755529075796501159441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P00AtanP5 * (q11EdgeS003G008082P00AtanDown ^ 2)) = q11EdgeS003G008082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P00AtanDown ^ 2) 5 q11EdgeS003G008082P00AtanP5 q11EdgeS003G008082P00AtanP6 q11EdgeS003G008082P00AtanP5_exact hBridge19
def q11EdgeS003G008082P00AtanSeries : QI := ⟨((2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Rat) / (45045 * 2 ^ 507)), ((2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G008082P00AtanShifted : QI := ⟨((2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Rat) / (45045 * 2 ^ 507)), ((2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G008082P00AtanPositive : QI := ⟨((527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G008082P00AtanValue : QI := ⟨((1610519916791 : Rat) / 1099511627776), ((1610519916793 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4d86f23bda2baa1c : q11EdgeS003G008082P00AtanSeries.lo = N3.frac (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_507e4c0ea1f22464 : q11EdgeS003G008082P00AtanSeries.hi = N3.frac (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanSeries_exact : atser q11EdgeS003G008082P00AtanRatio = q11EdgeS003G008082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082P00AtanRatio q11EdgeS003G008082P00AtanDown q11EdgeS003G008082P00AtanUp q11EdgeS003G008082P00AtanH0 q11EdgeS003G008082P00AtanP6 q11EdgeS003G008082P00AtanSeries
    q11EdgeS003G008082P00AtanDown_exact q11EdgeS003G008082P00AtanUp_exact q11EdgeS003G008082P00AtanH0_exact q11EdgeS003G008082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P00AtanDown = N3.frac (58513926421) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G008082P00AtanUp = N3.frac (117027852843) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082P00AtanH0 = N3.frac (8705015540109640509622830719514765302107689745519287294240459674500668067034005501129133250462921716556905820414383863357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3187265e589eb13d
  have hBridge7 : q11EdgeS003G008082P00AtanP6 = N3.frac (1611056958798661752297685527678090321591449319803318565224890292638186469994359337819022348378465205383571664755529075796501159441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a5ac56e18a41c522
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (58513926421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58513926421 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (58513926421 : Int) * (8705015540109640509622830719514765302107689745519287294240459674500668067034005501129133250462921716556905820414383863357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (509364638807637079052831259183425465710613193987611791171546434474949701189772093597979335437091965511293804635153897110521216055297 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanH0) = N3.frac (509364638807637079052831259183425465710613193987611791171546434474949701189772093597979335437091965511293804635153897110521216055297) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58513926421 : Int) * (1611056958798661752297685527678090321591449319803318565224890292638186469994359337819022348378465205383571664755529075796501159441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (94269268347184922327213698655152336051394293121721880717192519901228001080127666578176556307172141688722965473685507294082600812771863490661 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanP6) = N3.frac (94269268347184922327213698655152336051394293121721880717192519901228001080127666578176556307172141688722965473685507294082600812771863490661) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (94269268347184922327213698655152336051394293121721880717192519901228001080127666578176556307172141688722965473685507294082600812771863490661 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (94269268347184922327213698655152336051394293121721880717192519901228001080127666578176556307172141688722965473685507294082600812771863490661 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanP6) / (13 : Rat)) = N3.frac (94269268347184922327213698655152336051394293121721880717192519901228001080127666578176556307172141688722965473685507294082600812771863490661) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((509364638807637079052831259183425465710613193987611791171546434474949701189772093597979335437091965511293804635153897110521216055297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (94269268347184922327213698655152336051394293121721880717192519901228001080127666578176556307172141688722965473685507294082600812771863490661 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanH0) - ((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanP6) / (13 : Rat))) = N3.frac (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((509364638807637079052831259183425465710613193987611791171546434474949701189772093597979335437091965511293804635153897110521216055297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (94269268347184922327213698655152336051394293121721880717192519901228001080127666578176556307172141688722965473685507294082600812771863490661 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2001298206223331315191390331541584456808861234816407387253290829430627300279681547419853760891607276942401466599101821771504383860837100588108036544161236749 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanH0) + ((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanP6) / (13 : Rat))) = N3.frac (2001298206223331315191390331541584456808861234816407387253290829430627300279681547419853760891607276942401466599101821771504383860837100588108036544161236749) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((117027852843 : Int) * 549755813888 - (58513926421 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G008082P00AtanUp - q11EdgeS003G008082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2001298206223331315191390331541584456808861234816407387253290829430627300279681547419853760891607276942401466599101821771504383860837100588108036544161236749 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanH0) + ((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P00AtanUp - q11EdgeS003G008082P00AtanDown)) = N3.frac (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082P00AtanSeries.lo = N3.frac (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d86f23bda2baa1c
  have hBridge52 : q11EdgeS003G008082P00AtanSeries.hi = N3.frac (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_507e4c0ea1f22464
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanH0) - ((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanP6) / (13 : Rat))) = q11EdgeS003G008082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanH0) + ((q11EdgeS003G008082P00AtanDown * q11EdgeS003G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P00AtanUp - q11EdgeS003G008082P00AtanDown)) = q11EdgeS003G008082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8ca761dbfc447750 : q11EdgeS003G008082P00AtanShifted.lo = N3.frac (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d28de271b86c341 : q11EdgeS003G008082P00AtanShifted.hi = N3.frac (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanShifted_exact : atanS q11EdgeS003G008082P00AtanReduced = q11EdgeS003G008082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082P00AtanReduced q11EdgeS003G008082P00AtanRatio q11EdgeS003G008082P00AtanIndex q11EdgeS003G008082P00AtanSeries q11EdgeS003G008082P00AtanShifted
    q11EdgeS003G008082P00AtanIndex_exact q11EdgeS003G008082P00AtanRatio_exact q11EdgeS003G008082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P00AtanSeries.lo = N3.frac (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d86f23bda2baa1c
  have hBridge5 : q11EdgeS003G008082P00AtanSeries.hi = N3.frac (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_507e4c0ea1f22464
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G008082P00AtanSeries.lo) = N3.frac (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G008082P00AtanSeries.hi) = N3.frac (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G008082P00AtanShifted.lo = N3.frac (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ca761dbfc447750
  have hBridge17 : q11EdgeS003G008082P00AtanShifted.hi = N3.frac (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d28de271b86c341
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G008082P00AtanSeries.lo) = q11EdgeS003G008082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G008082P00AtanSeries.hi) = q11EdgeS003G008082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G008082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_15bdb6c399ffdba4 : q11EdgeS003G008082P00AtanPositive.lo = N3.frac (527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05e3f3ce73363a50 : q11EdgeS003G008082P00AtanPositive.hi = N3.frac (527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P00AtanPositive_exact : atanP q11EdgeS003G008082P00AtanMagnitude = q11EdgeS003G008082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082P00AtanMagnitude q11EdgeS003G008082P00AtanReduced q11EdgeS003G008082P00AtanShifted q11EdgeS003G008082P00AtanPositive
    q11EdgeS003G008082P00AtanReduced_exact q11EdgeS003G008082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P00AtanMagnitude = N3.frac (43047895154471439) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (1 : Int) * 4581854900000000 < (43047895154471439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38466040254471438 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082P00AtanShifted.lo = N3.frac (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ca761dbfc447750
  have hBridge24 : q11EdgeS003G008082P00AtanShifted.hi = N3.frac (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d28de271b86c341
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2001298206240496740417096370367583486010037159650690297816809338401629586076352063774240521433394287246661109646086001961001913319861203867462716819017418509 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P00AtanShifted.hi) = N3.frac (527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2001298206222678029161744340029856865877181029127571224801957296797257156116766037372368476162220513407192763657198971620771743295289108164475527530170956019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P00AtanShifted.lo) = N3.frac (527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082P00AtanPositive.lo = N3.frac (527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15bdb6c399ffdba4
  have hBridge46 : q11EdgeS003G008082P00AtanPositive.hi = N3.frac (527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05e3f3ce73363a50
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P00AtanShifted.hi) = q11EdgeS003G008082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P00AtanShifted.lo) = q11EdgeS003G008082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082P00AtanValue_exact : atanI q11EdgeS003G008082P00AtanArgument = q11EdgeS003G008082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082P00AtanArgument q11EdgeS003G008082P00AtanMagnitude q11EdgeS003G008082P00AtanPositive q11EdgeS003G008082P00AtanValue
    q11EdgeS003G008082P00AtanMagnitude_exact q11EdgeS003G008082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P00AtanArgument = N3.frac (43047895154471439) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (0 : Int) * 4581854900000000 ≤ (43047895154471439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43047895154471439 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P00AtanPositive.lo = N3.frac (527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15bdb6c399ffdba4
  have hBridge10 : q11EdgeS003G008082P00AtanPositive.hi = N3.frac (527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05e3f3ce73363a50
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1610519916791 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56985610860765103270068232343587541925006317716791605114316571176511387182923575964448530481003004653819971481557793534765407998433111969633986615143505742201263275114496 rfl
  have hInt13 : (527291473506716524695364064661028414513771759837764276433554688257967383790589638739867688972901564076543526222823447396928624772426526608536340929290956687825406975882471 : Int) * 1099511627776 < ((1610519916791 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302999447568633604090146928529457389255654426824248076141237285454080279953425460472848591854984184698869703046093435465747754406619152508117926288331694257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G008082P00AtanPositive.lo) = N3.frac (1610519916791) 1099511627776 := root129_rdn_cert (1610519916791 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1610519916793 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70686013876245395021826853631839826698124363108352775213404446755488346175644047627821097649211496261003842219945178826393675672296571083173750561392447210190240871350271 rfl
  have hInt17 : (527291473507056389642677753959555996966070732418769803232838196021283323429922256243881549050968673292228172120241127300071585360194102816233211956939052454069452184931097 : Int) * 1099511627776 ≤ (1610519916793 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 289299044553153312338388307241205104482536381432686906042149409875103320960704988809476024686775693091685832307706050174119486732755693394578162342082752789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G008082P00AtanPositive.hi) = N3.frac (1610519916793) 1099511627776 := root129_rup_cert (1610519916793 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082P00AtanValue.lo = N3.frac (1610519916791) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082P00AtanValue.hi = N3.frac (1610519916793) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610519916791 : Int) * 1099511627776 = (1610519916791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082P00AtanPositive.lo) = q11EdgeS003G008082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610519916793 : Int) * 1099511627776 = (1610519916793 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082P00AtanPositive.hi) = q11EdgeS003G008082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082P00 : EV := ⟨⟨((-95882591479 : Rat) / 549755813888), ((-191765182955 : Rat) / 1099511627776)⟩, ⟨((1676216911599 : Rat) / 2199023255552), ((1676216911601 : Rat) / 2199023255552)⟩, ⟨((1610519916791 : Rat) / 1099511627776), ((1610519916793 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G008082P00AtU_exact : edge q11EdgeS003G008082P00U q11EdgeS003G008082Y = q11EdgeS003G008082P00 := by
  refine q11Edge082_exact q11EdgeS003G008082P00U q11EdgeS003G008082Y q11EdgeS003G008082P00LogArgument q11EdgeS003G008082P00AtanArgument q11EdgeS003G008082P00LogValue q11EdgeS003G008082P00AtanValue q11EdgeS003G008082P00
    q11EdgeS003G008082P00LogArgument_exact q11EdgeS003G008082P00AtanArgument_exact q11EdgeS003G008082P00LogValue_exact q11EdgeS003G008082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P00U = N3.frac (43047895154471439) (20200162032805000) := rfl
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
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (43047895154471439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43047895154471439 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082P00LogValue.lo = N3.frac (1676216911599) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G008082P00LogValue.hi = N3.frac (1676216911601) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1676216911599 : Int) * (2199023255552 : Int) = (1676216911599 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.lo) = N3.frac (1676216911599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1676216911601 : Int) * (2199023255552 : Int) = (1676216911601 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.hi) = N3.frac (1676216911601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082P00AtanValue.lo = N3.frac (1610519916791) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082P00AtanValue.hi = N3.frac (1610519916793) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1676216911599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-522806343953 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.lo) - (1 : Rat)) = N3.frac (-522806343953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (43047895154471439 : Int) * (-522806343953 : Int) * (44420626076056757322383360000 : Int) = (-22505712680581277203748858367 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.lo) - (1 : Rat))) = N3.frac (-22505712680581277203748858367) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1610519916791 : Int) * (138814456487677366632448 : Int) = (46119803576852722661875 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082P00AtanValue.lo) = N3.frac (46119803576852722661875) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-22505712680581277203748858367 : Int) * 138814456487677366632448 + (46119803576852722661875 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (-7747375535988405951948858367 : Int) * 44420626076056757322383360000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P00AtanValue.lo)) = N3.frac (-7747375535988405951948858367) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1676216911601 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-522806343951 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.hi) - (1 : Rat)) = N3.frac (-522806343951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (43047895154471439 : Int) * (-522806343951 : Int) * (44420626076056757322383360000 : Int) = (-22505712680495181413439915489 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.hi) - (1 : Rat))) = N3.frac (-22505712680495181413439915489) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (1610519916793 : Int) * (138814456487677366632448 : Int) = (46119803576909995848125 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082P00AtanValue.hi) = N3.frac (46119803576909995848125) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-22505712680495181413439915489 : Int) * 138814456487677366632448 + (46119803576909995848125 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (-7747375535883982742039915489 : Int) * 44420626076056757322383360000 * 138814456487677366632448 := rfl
  have hBridge77 : ((q11EdgeS003G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P00AtanValue.hi)) = N3.frac (-7747375535883982742039915489) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-191765182958 : Int) * 44420626076056757322383360000 ≤ (-7747375535988405951948858367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17356993828275116409731678208 rfl
  have hInt80 : (-7747375535988405951948858367 : Int) * 1099511627776 < ((-191765182958 : Int)+1) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27063632247781640912651681791 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P00AtanValue.lo))) = N3.frac (-191765182958) 1099511627776 := root129_rdn_cert (-191765182958 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-191765182955 : Int)-1) * 44420626076056757322383360000 < (-7747375535883982742039915489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43330275180738318294147137535 rfl
  have hInt84 : (-7747375535883982742039915489 : Int) * 1099511627776 ≤ (-191765182955 : Int) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1090350895318439028236222464 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P00AtanValue.hi))) = N3.frac (-191765182955) 1099511627776 := root129_rup_cert (-191765182955 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082P00.g.lo = N3.frac (-95882591479) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-191765182958 : Int) * 549755813888 = (-95882591479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P00AtanValue.lo))) = q11EdgeS003G008082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082P00.g.hi = N3.frac (-191765182955) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-191765182955 : Int) * 1099511627776 = (-191765182955 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P00AtanValue.hi))) = q11EdgeS003G008082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082P00.l.lo = N3.frac (1676216911599) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1676216911599 : Int) * 2199023255552 = (1676216911599 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.lo) = q11EdgeS003G008082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082P00.l.hi = N3.frac (1676216911601) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1676216911601 : Int) * 2199023255552 = (1676216911601 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P00LogValue.hi) = q11EdgeS003G008082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082P00.a.lo = N3.frac (1610519916791) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1610519916791 : Int) * 1099511627776 = (1610519916791 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082P00AtanValue.lo = q11EdgeS003G008082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082P00.a.hi = N3.frac (1610519916793) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1610519916793 : Int) * 1099511627776 = (1610519916793 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G008082P00AtanValue.hi = q11EdgeS003G008082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082P00_exact : edge (q11EdgeS003G008082X - pinnedEdge 0) q11EdgeS003G008082Y = q11EdgeS003G008082P00 := by
  rw [q11EdgeS003G008082P00U_exact]
  exact q11EdgeS003G008082P00AtU_exact

end Li2Lean.P0.Q11Data
end
