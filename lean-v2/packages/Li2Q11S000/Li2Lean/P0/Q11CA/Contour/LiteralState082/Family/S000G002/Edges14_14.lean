/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082E0U : Rat := ((3007999309695466939129 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082E0LogArgument : Rat := ((9048089973842801635749053387143460191278641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082E0AtanArgument : Rat := ((3007999309695466939129 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082E0U_exact : q11EdgeS000G002082X = q11EdgeS000G002082E0U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082E0U = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007999309695466939129 : Int) * 1250004595902350605000 = (3007999309695466939129 : Int) * 1250004595902350605000 := rfl
  have hBridge6 : q11EdgeS000G002082X = q11EdgeS000G002082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G002082E0LogArgument_exact : q11EdgeS000G002082E0U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082E0LogArgument := by
  have hBridge1 : q11EdgeS000G002082E0U = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007999309695466939129 : Int) * (3007999309695466939129 : Int) * (1562511489776998830916296564343866025000000 : Int) = (9048059847128405626148428387143460191278641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082E0U * q11EdgeS000G002082E0U) = N3.frac (9048059847128405626148428387143460191278641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0U ^ 2) = (q11EdgeS000G002082E0U * q11EdgeS000G002082E0U) := pow_two q11EdgeS000G002082E0U
  have hBridge8 : (q11EdgeS000G002082E0U ^ 2) = N3.frac (9048059847128405626148428387143460191278641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9048059847128405626148428387143460191278641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (9048089973842801635749053387143460191278641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082E0U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (9048089973842801635749053387143460191278641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082E0LogArgument = N3.frac (9048089973842801635749053387143460191278641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9048089973842801635749053387143460191278641 : Int) * 1562511489776998830916296564343866025000000 = (9048089973842801635749053387143460191278641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082E0U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082E0AtanArgument_exact : q11EdgeS000G002082E0U / q11EdgeS000G002082Y = q11EdgeS000G002082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G002082E0U = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007999309695466939129 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (3007999309695466939129 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082E0U / q11EdgeS000G002082Y) = N3.frac (3007999309695466939129) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082E0AtanArgument = N3.frac (3007999309695466939129) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007999309695466939129 : Int) * 5488780775000000000 = (3007999309695466939129 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082E0U / q11EdgeS000G002082Y) = q11EdgeS000G002082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082E0LogK : Int := 3
def q11EdgeS000G002082E0LogDown : Rat := ((795872558417 : Rat) / 1099511627776)
def q11EdgeS000G002082E0LogUp : Rat := ((397936279209 : Rat) / 549755813888)
def q11EdgeS000G002082E0LogY : Rat := ((-303639069359 : Rat) / 1895384186193)
theorem q11EdgeS000G002082E0LogK_exact : logRed q11EdgeS000G002082E0LogArgument = q11EdgeS000G002082E0LogK := by
  have hBridge1 : q11EdgeS000G002082E0LogArgument = N3.frac (9048089973842801635749053387143460191278641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-406863668025633938581238427326212805813039 : Int) * 9048089973842801635749053387143460191278641 + (2356039683208373792724769669753842117858200 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082E0LogArgument.num = (9048089973842801635749053387143460191278641 : Int) ∧ q11EdgeS000G002082E0LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (-406863668025633938581238427326212805813039) (2356039683208373792724769669753842117858200) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9048089973842801635749053387143460191278641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9048089973842801635749053387143460191278641 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9048089973842801635749053387143460191278641 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250045959107995323665186257375464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9048089973842801635749053387143460191278641 : Int) * 1 * (6250045959107995323665186257375464100000000 : Int) = (9048089973842801635749053387143460191278641 : Int) * 1562511489776998830916296564343866025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082E0LogArgument / pow2z (2 : Int)) = N3.frac (9048089973842801635749053387143460191278641) (6250045959107995323665186257375464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6250045959107995323665186257375464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250045959107995323665186257375464099999999 rfl
  have hInt41 : (4 : Int) * 6250045959107995323665186257375464100000000 < (9048089973842801635749053387143460191278641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144086085096423612586415131928524173835922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G002082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G002082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9048089973842801635749053387143460191278641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G002082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G002082E0LogDown_exact : rdn (q11EdgeS000G002082E0LogArgument / pow2z q11EdgeS000G002082E0LogK) = q11EdgeS000G002082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G002082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E0LogArgument = N3.frac (9048089973842801635749053387143460191278641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500091918215990647330372514750928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048089973842801635749053387143460191278641 : Int) * 1 * (12500091918215990647330372514750928200000000 : Int) = (9048089973842801635749053387143460191278641 : Int) * 1562511489776998830916296564343866025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E0LogArgument / pow2z q11EdgeS000G002082E0LogK) = N3.frac (9048089973842801635749053387143460191278641) (12500091918215990647330372514750928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500091918215990647330372514750928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795872558417 : Int) * 12500091918215990647330372514750928200000000 ≤ (9048089973842801635749053387143460191278641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5378485571749578404752927686362225291132416 rfl
  have hInt18 : (9048089973842801635749053387143460191278641 : Int) * 1099511627776 < ((795872558417 : Int)+1) * 12500091918215990647330372514750928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7121606346466412242577444828388702908867583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082E0LogArgument / pow2z q11EdgeS000G002082E0LogK)) = N3.frac (795872558417) 1099511627776 := root129_rdn_cert (795872558417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082E0LogDown = N3.frac (795872558417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795872558417 : Int) * 1099511627776 = (795872558417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082E0LogArgument / pow2z q11EdgeS000G002082E0LogK)) = q11EdgeS000G002082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082E0LogUp_exact : rup (q11EdgeS000G002082E0LogArgument / pow2z q11EdgeS000G002082E0LogK) = q11EdgeS000G002082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G002082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E0LogArgument = N3.frac (9048089973842801635749053387143460191278641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500091918215990647330372514750928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048089973842801635749053387143460191278641 : Int) * 1 * (12500091918215990647330372514750928200000000 : Int) = (9048089973842801635749053387143460191278641 : Int) * 1562511489776998830916296564343866025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E0LogArgument / pow2z q11EdgeS000G002082E0LogK) = N3.frac (9048089973842801635749053387143460191278641) (12500091918215990647330372514750928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500091918215990647330372514750928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795872558418 : Int)-1) * 12500091918215990647330372514750928200000000 < (9048089973842801635749053387143460191278641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5378485571749578404752927686362225291132415 rfl
  have hInt18 : (9048089973842801635749053387143460191278641 : Int) * 1099511627776 ≤ (795872558418 : Int) * 12500091918215990647330372514750928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7121606346466412242577444828388702908867584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082E0LogArgument / pow2z q11EdgeS000G002082E0LogK)) = N3.frac (795872558418) 1099511627776 := root129_rup_cert (795872558418 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082E0LogUp = N3.frac (397936279209) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795872558418 : Int) * 549755813888 = (397936279209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082E0LogArgument / pow2z q11EdgeS000G002082E0LogK)) = q11EdgeS000G002082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082E0LogY_exact : logCoordinate q11EdgeS000G002082E0LogDown = q11EdgeS000G002082E0LogY := by
  have hBridge1 : q11EdgeS000G002082E0LogDown = N3.frac (795872558417) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795872558417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303639069359 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082E0LogDown - (1 : Rat)) = N3.frac (-303639069359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795872558417 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895384186193 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082E0LogDown + (1 : Rat)) = N3.frac (1895384186193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303639069359 : Int) * 1099511627776 * (1895384186193 : Int) = (-303639069359 : Int) * 1099511627776 * (1895384186193 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082E0LogDown - (1 : Rat)) / (q11EdgeS000G002082E0LogDown + (1 : Rat))) = N3.frac (-303639069359) (1895384186193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082E0LogDown = ((q11EdgeS000G002082E0LogDown - (1 : Rat)) / (q11EdgeS000G002082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082E0LogDown = N3.frac (-303639069359) (1895384186193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt23 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303639069359 : Int) * 1895384186193 = (-303639069359 : Int) * 1895384186193 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082E0LogDown = q11EdgeS000G002082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082E0LogH0 : Rat := ((8606502251812317860374077208870620380799492215561897235008876482912149147283544073159965983325360852531361952715366509830244 : Rat) / 8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995)
def q11EdgeS000G002082E0LogH1 : Rat := ((804106044202250693822618591100680325109063524021343346448685289068714108207727640437550622506955729 : Rat) / 2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755)
def q11EdgeS000G002082E0LogH2 : Rat := ((134697290377842352924610100801966322682923517403303956310957015084735541024 : Rat) / 661120284527919885276020274908161919108251514247441229920656770630336882995)
def q11EdgeS000G002082E0LogH3 : Rat := ((5365124542706810406629449542552145735491820768085 : Rat) / 36805775467148694026232619971622910919144062444151)
def q11EdgeS000G002082E0LogH4 : Rat := ((498111895135139584249428 : Rat) / 4390810371775056645573971)
def q11EdgeS000G002082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082E0LogP1 : Rat := ((92196684441199612670881 : Rat) / 3592481213270500891833249)
def q11EdgeS000G002082E0LogP2 : Rat := ((8500228621950138735336321338143418246425316161 : Rat) / 12905921267701490113094555054984657075544021896001)
def q11EdgeS000G002082E0LogP3 : Rat := ((783692895935989980356300223634352567542872530027374577790592063407841 : Rat) / 46364279694165810136240382915637329392007249051119255085344760537711937249)
def q11EdgeS000G002082E0LogP4 : Rat := ((72253886625420354585955849015065909648743508106371603777458513560088799547793041048807777921 : Rat) / 166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001)
def q11EdgeS000G002082E0LogP5 : Rat := ((6661568784854093592030531742968517050616063648463705735152248674152340506480279984713958374181621817192577511418401 : Rat) / 598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249)
def q11EdgeS000G002082E0LogP6 : Rat := ((614174555140538420668921350825693648730689842722948693236666325876568548804565129097177016848737827385177307271189462439981684298300281281 : Rat) / 2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001)
theorem q11EdgeS000G002082E0LogH6_exact : hsum (q11EdgeS000G002082E0LogY ^ 2) 6 0 = q11EdgeS000G002082E0LogH6 := by
  have hBridge1 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt2 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge6 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge8 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082E0LogH5_exact : hsum (q11EdgeS000G002082E0LogY ^ 2) 5 1 = q11EdgeS000G002082E0LogH5 := by
  have hBridge1 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt2 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge6 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge8 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92196684441199612670881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592481213270500891833249 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH6)) = q11EdgeS000G002082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 5 0 q11EdgeS000G002082E0LogH6 q11EdgeS000G002082E0LogH5 q11EdgeS000G002082E0LogH6_exact hBridge32
theorem q11EdgeS000G002082E0LogH4_exact : hsum (q11EdgeS000G002082E0LogY ^ 2) 4 2 = q11EdgeS000G002082E0LogH4 := by
  have hBridge1 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt2 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge6 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge8 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E0LogH4 = N3.frac (498111895135139584249428) (4390810371775056645573971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39517293345975509810165739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92196684441199612670881 : Int) * (1 : Int) * (39517293345975509810165739 : Int) = (92196684441199612670881 : Int) * 3592481213270500891833249 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH5) = N3.frac (92196684441199612670881) (39517293345975509810165739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39517293345975509810165739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4390810371775056645573971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39517293345975509810165739 + (92196684441199612670881 : Int) * 9) * (4390810371775056645573971 : Int) = (498111895135139584249428 : Int) * 9 * 39517293345975509810165739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH5)) = N3.frac (498111895135139584249428) (4390810371775056645573971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4390810371775056645573971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4390810371775056645573971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (498111895135139584249428 : Int) * 4390810371775056645573971 = (498111895135139584249428 : Int) * 4390810371775056645573971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH5)) = q11EdgeS000G002082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 4 1 q11EdgeS000G002082E0LogH5 q11EdgeS000G002082E0LogH4 q11EdgeS000G002082E0LogH5_exact hBridge32
theorem q11EdgeS000G002082E0LogH3_exact : hsum (q11EdgeS000G002082E0LogY ^ 2) 3 3 = q11EdgeS000G002082E0LogH3 := by
  have hBridge1 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt2 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge6 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge8 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E0LogH3 = N3.frac (5365124542706810406629449542552145735491820768085) (36805775467148694026232619971622910919144062444151) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E0LogH4 = N3.frac (498111895135139584249428) (4390810371775056645573971) := rfl
  have hInt19 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4390810371775056645573971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5257967923878384860890374281660415845592008920593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92196684441199612670881 : Int) * (498111895135139584249428 : Int) * (5257967923878384860890374281660415845592008920593 : Int) = (15308088404060792248439322984532841414258835356 : Int) * 3592481213270500891833249 * 4390810371775056645573971 := rfl
  have hBridge23 : ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH4) = N3.frac (15308088404060792248439322984532841414258835356) (5257967923878384860890374281660415845592008920593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5257967923878384860890374281660415845592008920593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36805775467148694026232619971622910919144062444151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5257967923878384860890374281660415845592008920593 + (15308088404060792248439322984532841414258835356 : Int) * 7) * (36805775467148694026232619971622910919144062444151 : Int) = (5365124542706810406629449542552145735491820768085 : Int) * 7 * 5257967923878384860890374281660415845592008920593 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH4)) = N3.frac (5365124542706810406629449542552145735491820768085) (36805775467148694026232619971622910919144062444151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36805775467148694026232619971622910919144062444151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36805775467148694026232619971622910919144062444151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5365124542706810406629449542552145735491820768085 : Int) * 36805775467148694026232619971622910919144062444151 = (5365124542706810406629449542552145735491820768085 : Int) * 36805775467148694026232619971622910919144062444151 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH4)) = q11EdgeS000G002082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 3 2 q11EdgeS000G002082E0LogH4 q11EdgeS000G002082E0LogH3 q11EdgeS000G002082E0LogH4_exact hBridge32
theorem q11EdgeS000G002082E0LogH2_exact : hsum (q11EdgeS000G002082E0LogY ^ 2) 2 4 = q11EdgeS000G002082E0LogH2 := by
  have hBridge1 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt2 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge6 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge8 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E0LogH2 = N3.frac (134697290377842352924610100801966322682923517403303956310957015084735541024) (661120284527919885276020274908161919108251514247441229920656770630336882995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E0LogH3 = N3.frac (5365124542706810406629449542552145735491820768085) (36805775467148694026232619971622910919144062444151) := rfl
  have hInt19 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36805775467148694026232619971622910919144062444151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132224056905583977055204054981632383821650302849488245984131354126067376599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92196684441199612670881 : Int) * (5365124542706810406629449542552145735491820768085 : Int) * (132224056905583977055204054981632383821650302849488245984131354126067376599 : Int) = (494646694451675173881209164066787772254642910763142065365132191733632885 : Int) * 3592481213270500891833249 * 36805775467148694026232619971622910919144062444151 := rfl
  have hBridge23 : ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH3) = N3.frac (494646694451675173881209164066787772254642910763142065365132191733632885) (132224056905583977055204054981632383821650302849488245984131354126067376599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132224056905583977055204054981632383821650302849488245984131354126067376599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (661120284527919885276020274908161919108251514247441229920656770630336882995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132224056905583977055204054981632383821650302849488245984131354126067376599 + (494646694451675173881209164066787772254642910763142065365132191733632885 : Int) * 5) * (661120284527919885276020274908161919108251514247441229920656770630336882995 : Int) = (134697290377842352924610100801966322682923517403303956310957015084735541024 : Int) * 5 * 132224056905583977055204054981632383821650302849488245984131354126067376599 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH3)) = N3.frac (134697290377842352924610100801966322682923517403303956310957015084735541024) (661120284527919885276020274908161919108251514247441229920656770630336882995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (661120284527919885276020274908161919108251514247441229920656770630336882995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (661120284527919885276020274908161919108251514247441229920656770630336882995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134697290377842352924610100801966322682923517403303956310957015084735541024 : Int) * 661120284527919885276020274908161919108251514247441229920656770630336882995 = (134697290377842352924610100801966322682923517403303956310957015084735541024 : Int) * 661120284527919885276020274908161919108251514247441229920656770630336882995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH3)) = q11EdgeS000G002082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 2 3 q11EdgeS000G002082E0LogH3 q11EdgeS000G002082E0LogH2 q11EdgeS000G002082E0LogH3_exact hBridge32
theorem q11EdgeS000G002082E0LogH1_exact : hsum (q11EdgeS000G002082E0LogY ^ 2) 1 5 = q11EdgeS000G002082E0LogH1 := by
  have hBridge1 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt2 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge6 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge8 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E0LogH1 = N3.frac (804106044202250693822618591100680325109063524021343346448685289068714108207727640437550622506955729) (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E0LogH2 = N3.frac (134697290377842352924610100801966322682923517403303956310957015084735541024) (661120284527919885276020274908161919108251514247441229920656770630336882995) := rfl
  have hInt19 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (661120284527919885276020274908161919108251514247441229920656770630336882995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92196684441199612670881 : Int) * (134697290377842352924610100801966322682923517403303956310957015084735541024 : Int) * (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 : Int) = (12418643576050564356927985660329332928563311171097538847806474978855743817273385475461347185722144 : Int) * 3592481213270500891833249 * 661120284527919885276020274908161919108251514247441229920656770630336882995 := rfl
  have hBridge23 : ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH2) = N3.frac (12418643576050564356927985660329332928563311171097538847806474978855743817273385475461347185722144) (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 + (12418643576050564356927985660329332928563311171097538847806474978855743817273385475461347185722144 : Int) * 3) * (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 : Int) = (804106044202250693822618591100680325109063524021343346448685289068714108207727640437550622506955729 : Int) * 3 * 2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH2)) = N3.frac (804106044202250693822618591100680325109063524021343346448685289068714108207727640437550622506955729) (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (804106044202250693822618591100680325109063524021343346448685289068714108207727640437550622506955729 : Int) * 2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 = (804106044202250693822618591100680325109063524021343346448685289068714108207727640437550622506955729 : Int) * 2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH2)) = q11EdgeS000G002082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 1 4 q11EdgeS000G002082E0LogH2 q11EdgeS000G002082E0LogH1 q11EdgeS000G002082E0LogH2_exact hBridge32
theorem q11EdgeS000G002082E0LogH0_exact : hsum (q11EdgeS000G002082E0LogY ^ 2) 0 6 = q11EdgeS000G002082E0LogH0 := by
  have hBridge1 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt2 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge6 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge8 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E0LogH0 = N3.frac (8606502251812317860374077208870620380799492215561897235008876482912149147283544073159965983325360852531361952715366509830244) (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E0LogH1 = N3.frac (804106044202250693822618591100680325109063524021343346448685289068714108207727640437550622506955729) (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755) := rfl
  have hInt19 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92196684441199612670881 : Int) * (804106044202250693822618591100680325109063524021343346448685289068714108207727640437550622506955729 : Int) * (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 : Int) = (74135911214576214555492040977954903059116590650490403439094970042621261976834612919369916468508457173414370114066114427249 : Int) * 3592481213270500891833249 * 2375062201878600388397071816321052976541500638550737422802636442269575093171362764886267825963700755 := rfl
  have hBridge23 : ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH1) = N3.frac (74135911214576214555492040977954903059116590650490403439094970042621261976834612919369916468508457173414370114066114427249) (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 + (74135911214576214555492040977954903059116590650490403439094970042621261976834612919369916468508457173414370114066114427249 : Int) * 1) * (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 : Int) = (8606502251812317860374077208870620380799492215561897235008876482912149147283544073159965983325360852531361952715366509830244 : Int) * 1 * 8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH1)) = N3.frac (8606502251812317860374077208870620380799492215561897235008876482912149147283544073159965983325360852531361952715366509830244) (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8606502251812317860374077208870620380799492215561897235008876482912149147283544073159965983325360852531361952715366509830244 : Int) * 8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 = (8606502251812317860374077208870620380799492215561897235008876482912149147283544073159965983325360852531361952715366509830244 : Int) * 8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082E0LogY ^ 2) * q11EdgeS000G002082E0LogH1)) = q11EdgeS000G002082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 0 5 q11EdgeS000G002082E0LogH1 q11EdgeS000G002082E0LogH0 q11EdgeS000G002082E0LogH1_exact hBridge32
theorem q11EdgeS000G002082E0LogP0_exact : (q11EdgeS000G002082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082E0LogP0 := by
  have hBridge1 : q11EdgeS000G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082E0LogP1_exact : (q11EdgeS000G002082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082E0LogP1 := by
  have hBridge1 : q11EdgeS000G002082E0LogP1 = N3.frac (92196684441199612670881) (3592481213270500891833249) := rfl
  have hBridge2 : q11EdgeS000G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt4 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge8 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge10 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92196684441199612670881 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1 * 3592481213270500891833249 := rfl
  have hBridge15 : (q11EdgeS000G002082E0LogP0 * (q11EdgeS000G002082E0LogY ^ 2)) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92196684441199612670881 : Int) * 3592481213270500891833249 = (92196684441199612670881 : Int) * 3592481213270500891833249 := rfl
  have hBridge19 : (q11EdgeS000G002082E0LogP0 * (q11EdgeS000G002082E0LogY ^ 2)) = q11EdgeS000G002082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 0 q11EdgeS000G002082E0LogP0 q11EdgeS000G002082E0LogP1 q11EdgeS000G002082E0LogP0_exact hBridge19
theorem q11EdgeS000G002082E0LogP2_exact : (q11EdgeS000G002082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082E0LogP2 := by
  have hBridge1 : q11EdgeS000G002082E0LogP2 = N3.frac (8500228621950138735336321338143418246425316161) (12905921267701490113094555054984657075544021896001) := rfl
  have hBridge2 : q11EdgeS000G002082E0LogP1 = N3.frac (92196684441199612670881) (3592481213270500891833249) := rfl
  have hBridge3 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt4 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge8 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge10 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge9.trans hBridge8
  have hInt11 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12905921267701490113094555054984657075544021896001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92196684441199612670881 : Int) * (92196684441199612670881 : Int) * (12905921267701490113094555054984657075544021896001 : Int) = (8500228621950138735336321338143418246425316161 : Int) * 3592481213270500891833249 * 3592481213270500891833249 := rfl
  have hBridge15 : (q11EdgeS000G002082E0LogP1 * (q11EdgeS000G002082E0LogY ^ 2)) = N3.frac (8500228621950138735336321338143418246425316161) (12905921267701490113094555054984657075544021896001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12905921267701490113094555054984657075544021896001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12905921267701490113094555054984657075544021896001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8500228621950138735336321338143418246425316161 : Int) * 12905921267701490113094555054984657075544021896001 = (8500228621950138735336321338143418246425316161 : Int) * 12905921267701490113094555054984657075544021896001 := rfl
  have hBridge19 : (q11EdgeS000G002082E0LogP1 * (q11EdgeS000G002082E0LogY ^ 2)) = q11EdgeS000G002082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 1 q11EdgeS000G002082E0LogP1 q11EdgeS000G002082E0LogP2 q11EdgeS000G002082E0LogP1_exact hBridge19
theorem q11EdgeS000G002082E0LogP3_exact : (q11EdgeS000G002082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082E0LogP3 := by
  have hBridge1 : q11EdgeS000G002082E0LogP3 = N3.frac (783692895935989980356300223634352567542872530027374577790592063407841) (46364279694165810136240382915637329392007249051119255085344760537711937249) := rfl
  have hBridge2 : q11EdgeS000G002082E0LogP2 = N3.frac (8500228621950138735336321338143418246425316161) (12905921267701490113094555054984657075544021896001) := rfl
  have hBridge3 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt4 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge8 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge10 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge9.trans hBridge8
  have hInt11 : (12905921267701490113094555054984657075544021896001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46364279694165810136240382915637329392007249051119255085344760537711937249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8500228621950138735336321338143418246425316161 : Int) * (92196684441199612670881 : Int) * (46364279694165810136240382915637329392007249051119255085344760537711937249 : Int) = (783692895935989980356300223634352567542872530027374577790592063407841 : Int) * 12905921267701490113094555054984657075544021896001 * 3592481213270500891833249 := rfl
  have hBridge15 : (q11EdgeS000G002082E0LogP2 * (q11EdgeS000G002082E0LogY ^ 2)) = N3.frac (783692895935989980356300223634352567542872530027374577790592063407841) (46364279694165810136240382915637329392007249051119255085344760537711937249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46364279694165810136240382915637329392007249051119255085344760537711937249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46364279694165810136240382915637329392007249051119255085344760537711937249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (783692895935989980356300223634352567542872530027374577790592063407841 : Int) * 46364279694165810136240382915637329392007249051119255085344760537711937249 = (783692895935989980356300223634352567542872530027374577790592063407841 : Int) * 46364279694165810136240382915637329392007249051119255085344760537711937249 := rfl
  have hBridge19 : (q11EdgeS000G002082E0LogP2 * (q11EdgeS000G002082E0LogY ^ 2)) = q11EdgeS000G002082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 2 q11EdgeS000G002082E0LogP2 q11EdgeS000G002082E0LogP3 q11EdgeS000G002082E0LogP2_exact hBridge19
theorem q11EdgeS000G002082E0LogP4_exact : (q11EdgeS000G002082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082E0LogP4 := by
  have hBridge1 : q11EdgeS000G002082E0LogP4 = N3.frac (72253886625420354585955849015065909648743508106371603777458513560088799547793041048807777921) (166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001) := rfl
  have hBridge2 : q11EdgeS000G002082E0LogP3 = N3.frac (783692895935989980356300223634352567542872530027374577790592063407841) (46364279694165810136240382915637329392007249051119255085344760537711937249) := rfl
  have hBridge3 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt4 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge8 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge10 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge9.trans hBridge8
  have hInt11 : (46364279694165810136240382915637329392007249051119255085344760537711937249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (783692895935989980356300223634352567542872530027374577790592063407841 : Int) * (92196684441199612670881 : Int) * (166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001 : Int) = (72253886625420354585955849015065909648743508106371603777458513560088799547793041048807777921 : Int) * 46364279694165810136240382915637329392007249051119255085344760537711937249 * 3592481213270500891833249 := rfl
  have hBridge15 : (q11EdgeS000G002082E0LogP3 * (q11EdgeS000G002082E0LogY ^ 2)) = N3.frac (72253886625420354585955849015065909648743508106371603777458513560088799547793041048807777921) (166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72253886625420354585955849015065909648743508106371603777458513560088799547793041048807777921 : Int) * 166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001 = (72253886625420354585955849015065909648743508106371603777458513560088799547793041048807777921 : Int) * 166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001 := rfl
  have hBridge19 : (q11EdgeS000G002082E0LogP3 * (q11EdgeS000G002082E0LogY ^ 2)) = q11EdgeS000G002082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 3 q11EdgeS000G002082E0LogP3 q11EdgeS000G002082E0LogP4 q11EdgeS000G002082E0LogP3_exact hBridge19
theorem q11EdgeS000G002082E0LogP5_exact : (q11EdgeS000G002082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082E0LogP5 := by
  have hBridge1 : q11EdgeS000G002082E0LogP5 = N3.frac (6661568784854093592030531742968517050616063648463705735152248674152340506480279984713958374181621817192577511418401) (598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249) := rfl
  have hBridge2 : q11EdgeS000G002082E0LogP4 = N3.frac (72253886625420354585955849015065909648743508106371603777458513560088799547793041048807777921) (166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001) := rfl
  have hBridge3 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt4 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge8 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge10 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge9.trans hBridge8
  have hInt11 : (166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72253886625420354585955849015065909648743508106371603777458513560088799547793041048807777921 : Int) * (92196684441199612670881 : Int) * (598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249 : Int) = (6661568784854093592030531742968517050616063648463705735152248674152340506480279984713958374181621817192577511418401 : Int) * 166562803768109637627846594910827091861351992833428338742003075172152019521108557537478522859792001 * 3592481213270500891833249 := rfl
  have hBridge15 : (q11EdgeS000G002082E0LogP4 * (q11EdgeS000G002082E0LogY ^ 2)) = N3.frac (6661568784854093592030531742968517050616063648463705735152248674152340506480279984713958374181621817192577511418401) (598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6661568784854093592030531742968517050616063648463705735152248674152340506480279984713958374181621817192577511418401 : Int) * 598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249 = (6661568784854093592030531742968517050616063648463705735152248674152340506480279984713958374181621817192577511418401 : Int) * 598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249 := rfl
  have hBridge19 : (q11EdgeS000G002082E0LogP4 * (q11EdgeS000G002082E0LogY ^ 2)) = q11EdgeS000G002082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 4 q11EdgeS000G002082E0LogP4 q11EdgeS000G002082E0LogP5 q11EdgeS000G002082E0LogP4_exact hBridge19
theorem q11EdgeS000G002082E0LogP6_exact : (q11EdgeS000G002082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082E0LogP6 := by
  have hBridge1 : q11EdgeS000G002082E0LogP6 = N3.frac (614174555140538420668921350825693648730689842722948693236666325876568548804565129097177016848737827385177307271189462439981684298300281281) (2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001) := rfl
  have hBridge2 : q11EdgeS000G002082E0LogP5 = N3.frac (6661568784854093592030531742968517050616063648463705735152248674152340506480279984713958374181621817192577511418401) (598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249) := rfl
  have hBridge3 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hInt4 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge8 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge10 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge9.trans hBridge8
  have hInt11 : (598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6661568784854093592030531742968517050616063648463705735152248674152340506480279984713958374181621817192577511418401 : Int) * (92196684441199612670881 : Int) * (2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001 : Int) = (614174555140538420668921350825693648730689842722948693236666325876568548804565129097177016848737827385177307271189462439981684298300281281 : Int) * 598373743366594868667796881904160955581792576292488271304893768435005851696834169938950893000350687466661259039571716041249 * 3592481213270500891833249 := rfl
  have hBridge15 : (q11EdgeS000G002082E0LogP5 * (q11EdgeS000G002082E0LogY ^ 2)) = N3.frac (614174555140538420668921350825693648730689842722948693236666325876568548804565129097177016848737827385177307271189462439981684298300281281) (2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (614174555140538420668921350825693648730689842722948693236666325876568548804565129097177016848737827385177307271189462439981684298300281281 : Int) * 2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001 = (614174555140538420668921350825693648730689842722948693236666325876568548804565129097177016848737827385177307271189462439981684298300281281 : Int) * 2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001 := rfl
  have hBridge19 : (q11EdgeS000G002082E0LogP5 * (q11EdgeS000G002082E0LogY ^ 2)) = q11EdgeS000G002082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0LogY ^ 2) 5 q11EdgeS000G002082E0LogP5 q11EdgeS000G002082E0LogP6 q11EdgeS000G002082E0LogP5_exact hBridge19
def q11EdgeS000G002082E0LogPositive : QI := ⟨((60344607535 : Rat) / 34359738368), ((1931027441329 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082E0LogPositive_exact : logPos q11EdgeS000G002082E0LogArgument q11EdgeS000G002082E0LogK = q11EdgeS000G002082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082E0LogArgument q11EdgeS000G002082E0LogK q11EdgeS000G002082E0LogDown q11EdgeS000G002082E0LogUp q11EdgeS000G002082E0LogY q11EdgeS000G002082E0LogH0 q11EdgeS000G002082E0LogP6 q11EdgeS000G002082E0LogPositive
    q11EdgeS000G002082E0LogDown_exact q11EdgeS000G002082E0LogUp_exact q11EdgeS000G002082E0LogY_exact q11EdgeS000G002082E0LogH0_exact q11EdgeS000G002082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E0LogDown = N3.frac (795872558417) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082E0LogUp = N3.frac (397936279209) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G002082E0LogY = N3.frac (-303639069359) (1895384186193) := rfl
  have hBridge7 : q11EdgeS000G002082E0LogH0 = N3.frac (8606502251812317860374077208870620380799492215561897235008876482912149147283544073159965983325360852531361952715366509830244) (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995) := rfl
  have hBridge8 : q11EdgeS000G002082E0LogP6 = N3.frac (614174555140538420668921350825693648730689842722948693236666325876568548804565129097177016848737827385177307271189462439981684298300281281) (2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795872558417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795872558416 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895384186193 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895384186192 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303639069359 : Int) * 1 < (0 : Int) * 1895384186193 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303639069358 rfl
  have hBridge16 : q11EdgeS000G002082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082E0LogY) = N3.frac (303639069359) (1895384186193) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303639069359) (1895384186193))
  have hInt18 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303639069359 : Int) * (8606502251812317860374077208870620380799492215561897235008876482912149147283544073159965983325360852531361952715366509830244 : Int) * (16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 : Int) = (-2613270334176430066256678907309887431862936008712979493698490569375626033235780745269552281513009881365473582683274850063451213231893596 : Int) * 1895384186193 * 8532366340597741645818585167892665477740375624911406831569781512869527885306709460240596066856852395357947582601300395402995 := rfl
  have hBridge22 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0) = N3.frac (-2613270334176430066256678907309887431862936008712979493698490569375626033235780745269552281513009881365473582683274850063451213231893596) (16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2613270334176430066256678907309887431862936008712979493698490569375626033235780745269552281513009881365473582683274850063451213231893596 : Int) * (16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 : Int) = (-5226540668352860132513357814619774863725872017425958987396981138751252066471561490539104563026019762730947165366549700126902426463787192 : Int) * 1 * 16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) = N3.frac (-5226540668352860132513357814619774863725872017425958987396981138751252066471561490539104563026019762730947165366549700126902426463787192) (16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4074405852282830974474137696104047905706596553381427883737101871216237389539195981289711762091003537128788757104963262137165318198781866855337319939628493970193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303639069359 : Int) * (614174555140538420668921350825693648730689842722948693236666325876568548804565129097177016848737827385177307271189462439981684298300281281 : Int) * (4074405852282830974474137696104047905706596553381427883737101871216237389539195981289711762091003537128788757104963262137165318198781866855337319939628493970193 : Int) = (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879 : Int) * 1895384186193 * 2149646431558836068701526211237816746740387714335679835027554494461693990364489113211038135801600054564916553848431426790651746436057940072513688001 := rfl
  have hBridge32 : ((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) = N3.frac (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879) (4074405852282830974474137696104047905706596553381427883737101871216237389539195981289711762091003537128788757104963262137165318198781866855337319939628493970193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895384186193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303639069359 : Int) * (-303639069359 : Int) * (3592481213270500891833249 : Int) = (92196684441199612670881 : Int) * 1895384186193 * 1895384186193 := rfl
  have hBridge37 : (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) = N3.frac (92196684441199612670881) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082E0LogY ^ 2) = (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogY) := pow_two q11EdgeS000G002082E0LogY
  have hBridge39 : (q11EdgeS000G002082E0LogY ^ 2) = N3.frac (92196684441199612670881) (3592481213270500891833249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3592481213270500891833249 - (92196684441199612670881 : Int) * 1) * (3592481213270500891833249 : Int) = (3500284528829301279162368 : Int) * 1 * 3592481213270500891833249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2)) = N3.frac (3500284528829301279162368) (3592481213270500891833249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4074405852282830974474137696104047905706596553381427883737101871216237389539195981289711762091003537128788757104963262137165318198781866855337319939628493970193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3592481213270500891833249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3969841154975390306170154690430767624277313880063483228853687598719093176259967250487286873361751406609344591789334027050553043530616691561925336699120675454976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3500284528829301279162368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879 : Int) * 3592481213270500891833249 * (3969841154975390306170154690430767624277313880063483228853687598719093176259967250487286873361751406609344591789334027050553043530616691561925336699120675454976 : Int) = (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879 : Int) * 4074405852282830974474137696104047905706596553381427883737101871216237389539195981289711762091003537128788757104963262137165318198781866855337319939628493970193 * (3500284528829301279162368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))) = N3.frac (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879) (3969841154975390306170154690430767624277313880063483228853687598719093176259967250487286873361751406609344591789334027050553043530616691561925336699120675454976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3969841154975390306170154690430767624277313880063483228853687598719093176259967250487286873361751406609344591789334027050553043530616691561925336699120675454976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1984920577487695153085077345215383812138656940031741614426843799359546588129983625243643436680875703304672295894667013525276521765308345780962668349560337727488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879 : Int) * (1984920577487695153085077345215383812138656940031741614426843799359546588129983625243643436680875703304672295894667013525276521765308345780962668349560337727488 : Int) = (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879 : Int) * 1 * 3969841154975390306170154690430767624277313880063483228853687598719093176259967250487286873361751406609344591789334027050553043530616691561925336699120675454976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2)))) = N3.frac (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879) (1984920577487695153085077345215383812138656940031741614426843799359546588129983625243643436680875703304672295894667013525276521765308345780962668349560337727488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G002082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G002082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G002082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397936279209 : Int) * 1099511627776 - (795872558417 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G002082E0LogUp - q11EdgeS000G002082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795872558417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795872558417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795872558417 : Int) = (1 : Int) * 1099511627776 * (795872558417 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082E0LogUp - q11EdgeS000G002082E0LogDown) / q11EdgeS000G002082E0LogDown) = N3.frac (1) (795872558417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1984920577487695153085077345215383812138656940031741614426843799359546588129983625243643436680875703304672295894667013525276521765308345780962668349560337727488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5226540668352860132513357814619774863725872017425958987396981138751252066471561490539104563026019762730947165366549700126902426463787192 : Int) * 1984920577487695153085077345215383812138656940031741614426843799359546588129983625243643436680875703304672295894667013525276521765308345780962668349560337727488 - (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879 : Int) * 16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035) * (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 : Int) = (-246974122521688723064827563246654148129279697769428593604045591837704780186775271692447643750234135668568673216103297107951601392011584475950775404479071173692271 : Int) * 16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 * 1984920577487695153085077345215383812138656940031741614426843799359546588129983625243643436680875703304672295894667013525276521765308345780962668349560337727488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))))) = N3.frac (-246974122521688723064827563246654148129279697769428593604045591837704780186775271692447643750234135668568673216103297107951601392011584475950775404479071173692271) (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-246974122521688723064827563246654148129279697769428593604045591837704780186775271692447643750234135668568673216103297107951601392011584475950775404479071173692271 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880) * (72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 : Int) = (127994871635158810397028593088019443777493256819081612469891481076031141960599708264897169208273115720520658154000540258625498480084504437158494684213258493029070627536537765313 : Int) * 764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))))) + ((q11EdgeS000G002082E0LogK : Rat) * L2.lo)) = N3.frac (127994871635158810397028593088019443777493256819081612469891481076031141960599708264897169208273115720520658154000540258625498480084504437158494684213258493029070627536537765313) (72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1984920577487695153085077345215383812138656940031741614426843799359546588129983625243643436680875703304672295894667013525276521765308345780962668349560337727488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5226540668352860132513357814619774863725872017425958987396981138751252066471561490539104563026019762730947165366549700126902426463787192 : Int) * 1984920577487695153085077345215383812138656940031741614426843799359546588129983625243643436680875703304672295894667013525276521765308345780962668349560337727488 + (186487390346850915506094929219078765726223715466470219686686540724775094063387327769770521270034616781014822011029552208243524013341240353690768368879 : Int) * 16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035) * (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 : Int) = (-246974122378093432497752358306961052630589048160236332694863522678956143828698449263639401367510834290642018294721884159458846191664070985678020332137179529655441 : Int) * 16172112232774396006533523489760900029300527410360840655177630953461026467080177752500816466160711796801046169783517395924434796349848035 * 1984920577487695153085077345215383812138656940031741614426843799359546588129983625243643436680875703304672295894667013525276521765308345780962668349560337727488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))))) = N3.frac (-246974122378093432497752358306961052630589048160236332694863522678956143828698449263639401367510834290642018294721884159458846191664070985678020332137179529655441) (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795872558417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-246974122378093432497752358306961052630589048160236332694863522678956143828698449263639401367510834290642018294721884159458846191664070985678020332137179529655441 : Int) * 795872558417 + (1 : Int) * 764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880) * (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 : Int) = (-246974122377133235523688125656596231580048702240182561129529820371795829600767029113602463552708832216398239329280229862175892306677575835231740922425992938566801 : Int) * 764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 * 795872558417 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))))) + ((q11EdgeS000G002082E0LogUp - q11EdgeS000G002082E0LogDown) / q11EdgeS000G002082E0LogDown)) = N3.frac (-246974122377133235523688125656596231580048702240182561129529820371795829600767029113602463552708832216398239329280229862175892306677575835231740922425992938566801) (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-246974122377133235523688125656596231580048702240182561129529820371795829600767029113602463552708832216398239329280229862175892306677575835231740922425992938566801 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880) * (72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 : Int) = (127994871648944695973604065047806450580151744125959683375341912921853057792229580316813812017837270778363565301998346682107688191377948979217508896315386462246607733282210200127 : Int) * 764194422332762633937754777907922767673382921912220521554334862753425436430043695718802723122137145772298833919446800207231460879643713125670627314580730025082880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))))) + ((q11EdgeS000G002082E0LogUp - q11EdgeS000G002082E0LogDown) / q11EdgeS000G002082E0LogDown)) + ((q11EdgeS000G002082E0LogK : Rat) * L2.hi)) = N3.frac (127994871648944695973604065047806450580151744125959683375341912921853057792229580316813812017837270778363565301998346682107688191377948979217508896315386462246607733282210200127) (72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1931027441120 : Int) * 72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 ≤ (127994871635158810397028593088019443777493256819081612469891481076031141960599708264897169208273115720520658154000540258625498480084504437158494684213258493029070627536537765313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25191060810045460775891970346432041054946145211783596885249211101721202827803312222432061797438597424762303407500721477607923964893412709588178397184144011168447254594100133888 rfl
  have hInt115 : (127994871635158810397028593088019443777493256819081612469891481076031141960599708264897169208273115720520658154000540258625498480084504437158494684213258493029070627536537765313 : Int) * 1099511627776 < ((1931027441120 : Int)+1) * 72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47688198521921190562471179096996262441737254171019416110884103293556338945996936469012594872381915897333456358071521278971614464332863032529763203098594676831552745405899866111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))))) + ((q11EdgeS000G002082E0LogK : Rat) * L2.lo))) = N3.frac (1931027441120) 1099511627776 := root129_rdn_cert (1931027441120 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1931027441329 : Int)-1) * 72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 < (127994871648944695973604065047806450580151744125959683375341912921853057792229580316813812017837270778363565301998346682107688191377948979217508896315386462246607733282210200127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24046610395159452617213549959163496752141255599307402971322757534217880826828700610993583225690100019938152128725427718158629523117669351385167726205941091272588324628491927551 rfl
  have hInt119 : (127994871648944695973604065047806450580151744125959683375341912921853057792229580316813812017837270778363565301998346682107688191377948979217508896315386462246607733282210200127 : Int) * 1099511627776 ≤ (1931027441329 : Int) * 72879259331966651338363149443428303496683399382803012996133314395277541773800248691444656669820513322095759765572242756579538429226275742117941600282738688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48832648936807198721149599484264806744542143783495610024810556861059660946971548080451073444130413302157607636846815038420908906108606390732773874076797596727411675371508072448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))))) + ((q11EdgeS000G002082E0LogUp - q11EdgeS000G002082E0LogDown) / q11EdgeS000G002082E0LogDown)) + ((q11EdgeS000G002082E0LogK : Rat) * L2.hi))) = N3.frac (1931027441329) 1099511627776 := root129_rup_cert (1931027441329 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082E0LogPositive.lo = N3.frac (60344607535) (34359738368) := rfl
  have hBridge122 : q11EdgeS000G002082E0LogPositive.hi = N3.frac (1931027441329) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1931027441120 : Int) * 34359738368 = (60344607535 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))))) + ((q11EdgeS000G002082E0LogK : Rat) * L2.lo))) = q11EdgeS000G002082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1931027441329 : Int) * 1099511627776 = (1931027441329 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082E0LogY * q11EdgeS000G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082E0LogY) * q11EdgeS000G002082E0LogP6) / ((1 : Rat) - (q11EdgeS000G002082E0LogY ^ 2))))) + ((q11EdgeS000G002082E0LogUp - q11EdgeS000G002082E0LogDown) / q11EdgeS000G002082E0LogDown)) + ((q11EdgeS000G002082E0LogK : Rat) * L2.hi))) = q11EdgeS000G002082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082E0LogValue : QI := ⟨((60344607535 : Rat) / 34359738368), ((1931027441329 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082E0LogValue_exact : logI q11EdgeS000G002082E0LogArgument = q11EdgeS000G002082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082E0LogArgument q11EdgeS000G002082E0LogK q11EdgeS000G002082E0LogPositive q11EdgeS000G002082E0LogValue q11EdgeS000G002082E0LogK_exact q11EdgeS000G002082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E0LogArgument = N3.frac (9048089973842801635749053387143460191278641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (9048089973842801635749053387143460191278641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9048089973842801635749053387143460191278640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082E0LogPositive.lo = N3.frac (60344607535) (34359738368) := rfl
  have hBridge10 : q11EdgeS000G002082E0LogPositive.hi = N3.frac (1931027441329) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082E0LogValue.lo = N3.frac (60344607535) (34359738368) := rfl
  have hBridge12 : q11EdgeS000G002082E0LogValue.hi = N3.frac (1931027441329) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (60344607535 : Int) * 34359738368 = (60344607535 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS000G002082E0LogPositive.lo = q11EdgeS000G002082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1931027441329 : Int) * 1099511627776 = (1931027441329 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082E0LogPositive.hi = q11EdgeS000G002082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082E0AtanMagnitude : Rat := ((3007999309695466939129 : Rat) / 5488780775000000000)
def q11EdgeS000G002082E0AtanReduced : Rat := ((5488780775000000000 : Rat) / 3007999309695466939129)
def q11EdgeS000G002082E0AtanRatio : Rat := ((5488780775000000000 : Rat) / 3007999309695466939129)
def q11EdgeS000G002082E0AtanDown : Rat := ((1003154865 : Rat) / 549755813888)
def q11EdgeS000G002082E0AtanUp : Rat := ((2006309731 : Rat) / 1099511627776)
def q11EdgeS000G002082E0AtanIndex : Nat := 0
theorem q11EdgeS000G002082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082E0AtanArgument = q11EdgeS000G002082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082E0AtanArgument = N3.frac (3007999309695466939129) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (3007999309695466939129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007999309695466939129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082E0AtanMagnitude = N3.frac (3007999309695466939129) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007999309695466939129 : Int) * 5488780775000000000 = (3007999309695466939129 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082E0AtanArgument = q11EdgeS000G002082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082E0AtanMagnitude = q11EdgeS000G002082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G002082E0AtanMagnitude = N3.frac (3007999309695466939129) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (3007999309695466939129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3002510528920466939128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (3007999309695466939129 : Int) = (5488780775000000000 : Int) * 1 * (3007999309695466939129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082E0AtanMagnitude) = N3.frac (5488780775000000000) (3007999309695466939129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082E0AtanReduced = N3.frac (5488780775000000000) (3007999309695466939129) := rfl
  have hInt14 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 3007999309695466939129 = (5488780775000000000 : Int) * 3007999309695466939129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082E0AtanMagnitude) = q11EdgeS000G002082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082E0AtanIndex_exact : atIdx q11EdgeS000G002082E0AtanReduced = q11EdgeS000G002082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G002082E0AtanReduced = N3.frac (5488780775000000000) (3007999309695466939129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007999309695466939129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007999309695466939128 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 3007999309695466939129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2964089063495466939128 rfl
  have hBridge13 : q11EdgeS000G002082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082E0AtanIndex]
theorem q11EdgeS000G002082E0AtanRatio_exact : (q11EdgeS000G002082E0AtanReduced - (q11EdgeS000G002082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082E0AtanReduced * ((q11EdgeS000G002082E0AtanIndex : Rat) / 4)) = q11EdgeS000G002082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G002082E0AtanReduced = N3.frac (5488780775000000000) (3007999309695466939129) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 3007999309695466939129) * (3007999309695466939129 : Int) = (5488780775000000000 : Int) * 3007999309695466939129 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082E0AtanReduced - ((q11EdgeS000G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (3007999309695466939129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007999309695466939129 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082E0AtanReduced * ((q11EdgeS000G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082E0AtanReduced * ((q11EdgeS000G002082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (3007999309695466939129 : Int) = (5488780775000000000 : Int) * 3007999309695466939129 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082E0AtanReduced - ((q11EdgeS000G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082E0AtanReduced * ((q11EdgeS000G002082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (3007999309695466939129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082E0AtanRatio = N3.frac (5488780775000000000) (3007999309695466939129) := rfl
  have hInt35 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007999309695466939129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 3007999309695466939129 = (5488780775000000000 : Int) * 3007999309695466939129 := rfl
  have hBridge38 : ((q11EdgeS000G002082E0AtanReduced - ((q11EdgeS000G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082E0AtanReduced * ((q11EdgeS000G002082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082E0AtanDown_exact : rdn q11EdgeS000G002082E0AtanRatio = q11EdgeS000G002082E0AtanDown := by
  have hBridge1 : q11EdgeS000G002082E0AtanRatio = N3.frac (5488780775000000000) (3007999309695466939129) := rfl
  have hInt2 : 0 < (3007999309695466939129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2006309730 : Int) * 3007999309695466939129 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1550566149532169574830 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((2006309730 : Int)+1) * 3007999309695466939129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457433160163297364298 rfl
  have hBridge5 : (rdn q11EdgeS000G002082E0AtanRatio) = N3.frac (2006309730) 1099511627776 := root129_rdn_cert (2006309730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2006309730 : Int) * 549755813888 = (1003154865 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082E0AtanRatio) = q11EdgeS000G002082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082E0AtanUp_exact : rup q11EdgeS000G002082E0AtanRatio = q11EdgeS000G002082E0AtanUp := by
  have hBridge1 : q11EdgeS000G002082E0AtanRatio = N3.frac (5488780775000000000) (3007999309695466939129) := rfl
  have hInt2 : 0 < (3007999309695466939129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2006309731 : Int)-1) * 3007999309695466939129 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1550566149532169574829 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (2006309731 : Int) * 3007999309695466939129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1457433160163297364299 rfl
  have hBridge5 : (rup q11EdgeS000G002082E0AtanRatio) = N3.frac (2006309731) 1099511627776 := root129_rup_cert (2006309731 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082E0AtanUp = N3.frac (2006309731) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2006309731 : Int) * 1099511627776 = (2006309731 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082E0AtanRatio) = q11EdgeS000G002082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082E0AtanH0 : Rat := ((194172871027920879325125452151496028854289691134123218362927654516768525469952216965021827384629978006538775376023584473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS000G002082E0AtanH1 : Rat := ((642463567148019981064203334989831185914210854200335927155398883582236594565214849741993396332437 : Rat) / (231 * 2 ^ 312))
def q11EdgeS000G002082E0AtanH2 : Rat := ((2125732819163176643036884414243279461818580463774879650853582868848263293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G002082E0AtanH3 : Rat := ((1004779773572910104922140192225154451173685254471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G002082E0AtanH4 : Rat := ((3324536947063081671927959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G002082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082E0AtanP1 : Rat := ((1006319683173168225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G002082E0AtanP2 : Rat := ((1012679304741745675605332584149650625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G002082E0AtanP3 : Rat := ((1019079117103737782838141301237048485642610008101390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G002082E0AtanP4 : Rat := ((1025519374252225405584222607289590531361911345142887605079325309562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G002082E0AtanP5 : Rat := ((1032000331785445201934429899754019149629130636411043264693812053319292710368253170400390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G002082E0AtanP6 : Rat := ((1038522246916933705279223109959938120758047742356035276426382770103082339838898620610975574695030058837890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G002082E0AtanH6_exact : hsum (-q11EdgeS000G002082E0AtanDown ^ 2) 6 0 = q11EdgeS000G002082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge8 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (-1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082E0AtanH5_exact : hsum (-q11EdgeS000G002082E0AtanDown ^ 2) 5 1 = q11EdgeS000G002082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge8 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (-1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1006319683173168225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH6)) = q11EdgeS000G002082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E0AtanDown ^ 2) 5 0 q11EdgeS000G002082E0AtanH6 q11EdgeS000G002082E0AtanH5 q11EdgeS000G002082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e46f2bc93fcf185 : q11EdgeS000G002082E0AtanH4 = N3.frac (3324536947063081671927959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanH4_exact : hsum (-q11EdgeS000G002082E0AtanDown ^ 2) 4 2 = q11EdgeS000G002082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge8 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (-1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E0AtanH4 = N3.frac (3324536947063081671927959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e46f2bc93fcf185
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1006319683173168225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1006319683173168225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH5) = N3.frac (-1006319683173168225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1006319683173168225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324536947063081671927959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH5)) = N3.frac (3324536947063081671927959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324536947063081671927959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324536947063081671927959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH5)) = q11EdgeS000G002082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E0AtanDown ^ 2) 4 1 q11EdgeS000G002082E0AtanH5 q11EdgeS000G002082E0AtanH4 q11EdgeS000G002082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0dc8f96aa91bc939 : q11EdgeS000G002082E0AtanH3 = N3.frac (1004779773572910104922140192225154451173685254471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanH3_exact : hsum (-q11EdgeS000G002082E0AtanDown ^ 2) 3 3 = q11EdgeS000G002082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge8 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (-1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E0AtanH3 = N3.frac (1004779773572910104922140192225154451173685254471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0dc8f96aa91bc939
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E0AtanH4 = N3.frac (3324536947063081671927959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e46f2bc93fcf185
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1006319683173168225 : Int) * (3324536947063081671927959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-371727440807334699018609612874977109766975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH4) = N3.frac (-371727440807334699018609612874977109766975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-371727440807334699018609612874977109766975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004779773572910104922140192225154451173685254471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH4)) = N3.frac (1004779773572910104922140192225154451173685254471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004779773572910104922140192225154451173685254471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004779773572910104922140192225154451173685254471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH4)) = q11EdgeS000G002082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E0AtanDown ^ 2) 3 2 q11EdgeS000G002082E0AtanH4 q11EdgeS000G002082E0AtanH3 q11EdgeS000G002082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a145c9f9b0497fe : q11EdgeS000G002082E0AtanH2 = N3.frac (2125732819163176643036884414243279461818580463774879650853582868848263293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanH2_exact : hsum (-q11EdgeS000G002082E0AtanDown ^ 2) 2 4 = q11EdgeS000G002082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge8 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (-1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E0AtanH2 = N3.frac (2125732819163176643036884414243279461818580463774879650853582868848263293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7a145c9f9b0497fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E0AtanH3 = N3.frac (1004779773572910104922140192225154451173685254471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0dc8f96aa91bc939
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1006319683173168225 : Int) * (1004779773572910104922140192225154451173685254471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1011129663400698604078267608875507272219930719881627294918416383975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH3) = N3.frac (-1011129663400698604078267608875507272219930719881627294918416383975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1011129663400698604078267608875507272219930719881627294918416383975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125732819163176643036884414243279461818580463774879650853582868848263293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH3)) = N3.frac (2125732819163176643036884414243279461818580463774879650853582868848263293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125732819163176643036884414243279461818580463774879650853582868848263293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125732819163176643036884414243279461818580463774879650853582868848263293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH3)) = q11EdgeS000G002082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E0AtanDown ^ 2) 2 3 q11EdgeS000G002082E0AtanH3 q11EdgeS000G002082E0AtanH2 q11EdgeS000G002082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_405455ce0a6ac604 : q11EdgeS000G002082E0AtanH1 = N3.frac (642463567148019981064203334989831185914210854200335927155398883582236594565214849741993396332437) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanH1_exact : hsum (-q11EdgeS000G002082E0AtanDown ^ 2) 1 5 = q11EdgeS000G002082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge8 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (-1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E0AtanH1 = N3.frac (642463567148019981064203334989831185914210854200335927155398883582236594565214849741993396332437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_405455ce0a6ac604
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E0AtanH2 = N3.frac (2125732819163176643036884414243279461818580463774879650853582868848263293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7a145c9f9b0497fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1006319683173168225 : Int) * (2125732819163176643036884414243279461818580463774879650853582868848263293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-427833355418218724762522993137018711288471583679601744908340180144109914480231533556292985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH2) = N3.frac (-427833355418218724762522993137018711288471583679601744908340180144109914480231533556292985) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-427833355418218724762522993137018711288471583679601744908340180144109914480231533556292985 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642463567148019981064203334989831185914210854200335927155398883582236594565214849741993396332437 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH2)) = N3.frac (642463567148019981064203334989831185914210854200335927155398883582236594565214849741993396332437) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642463567148019981064203334989831185914210854200335927155398883582236594565214849741993396332437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642463567148019981064203334989831185914210854200335927155398883582236594565214849741993396332437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH2)) = q11EdgeS000G002082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E0AtanDown ^ 2) 1 4 q11EdgeS000G002082E0AtanH2 q11EdgeS000G002082E0AtanH1 q11EdgeS000G002082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_64a73368350306cf : q11EdgeS000G002082E0AtanH0 = N3.frac (194172871027920879325125452151496028854289691134123218362927654516768525469952216965021827384629978006538775376023584473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanH0_exact : hsum (-q11EdgeS000G002082E0AtanDown ^ 2) 0 6 = q11EdgeS000G002082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge8 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (-1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E0AtanH0 = N3.frac (194172871027920879325125452151496028854289691134123218362927654516768525469952216965021827384629978006538775376023584473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_64a73368350306cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E0AtanH1 = N3.frac (642463567148019981064203334989831185914210854200335927155398883582236594565214849741993396332437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_405455ce0a6ac604
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1006319683173168225 : Int) * (642463567148019981064203334989831185914210854200335927155398883582236594565214849741993396332437 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-215507911114232985657462011699977143263990730502816721535379354391419986036928027676719442886271356287360208404775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH1) = N3.frac (-215507911114232985657462011699977143263990730502816721535379354391419986036928027676719442886271356287360208404775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-215507911114232985657462011699977143263990730502816721535379354391419986036928027676719442886271356287360208404775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194172871027920879325125452151496028854289691134123218362927654516768525469952216965021827384629978006538775376023584473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH1)) = N3.frac (194172871027920879325125452151496028854289691134123218362927654516768525469952216965021827384629978006538775376023584473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194172871027920879325125452151496028854289691134123218362927654516768525469952216965021827384629978006538775376023584473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194172871027920879325125452151496028854289691134123218362927654516768525469952216965021827384629978006538775376023584473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082E0AtanDown ^ 2)) * q11EdgeS000G002082E0AtanH1)) = q11EdgeS000G002082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E0AtanDown ^ 2) 0 5 q11EdgeS000G002082E0AtanH1 q11EdgeS000G002082E0AtanH0 q11EdgeS000G002082E0AtanH1_exact hBridge33
theorem q11EdgeS000G002082E0AtanP0_exact : (q11EdgeS000G002082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e44c897b6c4a65fe : q11EdgeS000G002082E0AtanP1 = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanP1_exact : (q11EdgeS000G002082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G002082E0AtanP1 = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e44c897b6c4a65fe
  have hBridge2 : q11EdgeS000G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge10 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1006319683173168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E0AtanP0 * (q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1006319683173168225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1006319683173168225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E0AtanP0 * (q11EdgeS000G002082E0AtanDown ^ 2)) = q11EdgeS000G002082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0AtanDown ^ 2) 0 q11EdgeS000G002082E0AtanP0 q11EdgeS000G002082E0AtanP1 q11EdgeS000G002082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc03f2b49f173f84 : q11EdgeS000G002082E0AtanP2 = N3.frac (1012679304741745675605332584149650625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanP2_exact : (q11EdgeS000G002082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G002082E0AtanP2 = N3.frac (1012679304741745675605332584149650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc03f2b49f173f84
  have hBridge2 : q11EdgeS000G002082E0AtanP1 = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e44c897b6c4a65fe
  have hBridge3 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge10 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1006319683173168225 : Int) * (1006319683173168225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1012679304741745675605332584149650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E0AtanP1 * (q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (1012679304741745675605332584149650625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1012679304741745675605332584149650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1012679304741745675605332584149650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E0AtanP1 * (q11EdgeS000G002082E0AtanDown ^ 2)) = q11EdgeS000G002082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0AtanDown ^ 2) 1 q11EdgeS000G002082E0AtanP1 q11EdgeS000G002082E0AtanP2 q11EdgeS000G002082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a99657c6d28de0ca : q11EdgeS000G002082E0AtanP3 = N3.frac (1019079117103737782838141301237048485642610008101390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanP3_exact : (q11EdgeS000G002082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G002082E0AtanP3 = N3.frac (1019079117103737782838141301237048485642610008101390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a99657c6d28de0ca
  have hBridge2 : q11EdgeS000G002082E0AtanP2 = N3.frac (1012679304741745675605332584149650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc03f2b49f173f84
  have hBridge3 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge10 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1012679304741745675605332584149650625 : Int) * (1006319683173168225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1019079117103737782838141301237048485642610008101390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E0AtanP2 * (q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (1019079117103737782838141301237048485642610008101390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1019079117103737782838141301237048485642610008101390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1019079117103737782838141301237048485642610008101390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E0AtanP2 * (q11EdgeS000G002082E0AtanDown ^ 2)) = q11EdgeS000G002082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0AtanDown ^ 2) 2 q11EdgeS000G002082E0AtanP2 q11EdgeS000G002082E0AtanP3 q11EdgeS000G002082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8894e74282249324 : q11EdgeS000G002082E0AtanP4 = N3.frac (1025519374252225405584222607289590531361911345142887605079325309562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanP4_exact : (q11EdgeS000G002082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G002082E0AtanP4 = N3.frac (1025519374252225405584222607289590531361911345142887605079325309562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8894e74282249324
  have hBridge2 : q11EdgeS000G002082E0AtanP3 = N3.frac (1019079117103737782838141301237048485642610008101390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a99657c6d28de0ca
  have hBridge3 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge10 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1019079117103737782838141301237048485642610008101390625 : Int) * (1006319683173168225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1025519374252225405584222607289590531361911345142887605079325309562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E0AtanP3 * (q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (1025519374252225405584222607289590531361911345142887605079325309562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1025519374252225405584222607289590531361911345142887605079325309562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1025519374252225405584222607289590531361911345142887605079325309562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E0AtanP3 * (q11EdgeS000G002082E0AtanDown ^ 2)) = q11EdgeS000G002082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0AtanDown ^ 2) 3 q11EdgeS000G002082E0AtanP3 q11EdgeS000G002082E0AtanP4 q11EdgeS000G002082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c2d700d35548fa27 : q11EdgeS000G002082E0AtanP5 = N3.frac (1032000331785445201934429899754019149629130636411043264693812053319292710368253170400390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanP5_exact : (q11EdgeS000G002082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G002082E0AtanP5 = N3.frac (1032000331785445201934429899754019149629130636411043264693812053319292710368253170400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c2d700d35548fa27
  have hBridge2 : q11EdgeS000G002082E0AtanP4 = N3.frac (1025519374252225405584222607289590531361911345142887605079325309562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8894e74282249324
  have hBridge3 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge10 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1025519374252225405584222607289590531361911345142887605079325309562890625 : Int) * (1006319683173168225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1032000331785445201934429899754019149629130636411043264693812053319292710368253170400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E0AtanP4 * (q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (1032000331785445201934429899754019149629130636411043264693812053319292710368253170400390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1032000331785445201934429899754019149629130636411043264693812053319292710368253170400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1032000331785445201934429899754019149629130636411043264693812053319292710368253170400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E0AtanP4 * (q11EdgeS000G002082E0AtanDown ^ 2)) = q11EdgeS000G002082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0AtanDown ^ 2) 4 q11EdgeS000G002082E0AtanP4 q11EdgeS000G002082E0AtanP5 q11EdgeS000G002082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d7769117f63ac5f : q11EdgeS000G002082E0AtanP6 = N3.frac (1038522246916933705279223109959938120758047742356035276426382770103082339838898620610975574695030058837890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanP6_exact : (q11EdgeS000G002082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G002082E0AtanP6 = N3.frac (1038522246916933705279223109959938120758047742356035276426382770103082339838898620610975574695030058837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d7769117f63ac5f
  have hBridge2 : q11EdgeS000G002082E0AtanP5 = N3.frac (1032000331785445201934429899754019149629130636411043264693812053319292710368253170400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c2d700d35548fa27
  have hBridge3 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1003154865 : Int) * (1003154865 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1006319683173168225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E0AtanDown ^ 2) = (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanDown) := pow_two q11EdgeS000G002082E0AtanDown
  have hBridge10 : (q11EdgeS000G002082E0AtanDown ^ 2) = N3.frac (1006319683173168225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1032000331785445201934429899754019149629130636411043264693812053319292710368253170400390625 : Int) * (1006319683173168225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1038522246916933705279223109959938120758047742356035276426382770103082339838898620610975574695030058837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E0AtanP5 * (q11EdgeS000G002082E0AtanDown ^ 2)) = N3.frac (1038522246916933705279223109959938120758047742356035276426382770103082339838898620610975574695030058837890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1038522246916933705279223109959938120758047742356035276426382770103082339838898620610975574695030058837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1038522246916933705279223109959938120758047742356035276426382770103082339838898620610975574695030058837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E0AtanP5 * (q11EdgeS000G002082E0AtanDown ^ 2)) = q11EdgeS000G002082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E0AtanDown ^ 2) 5 q11EdgeS000G002082E0AtanP5 q11EdgeS000G002082E0AtanP6 q11EdgeS000G002082E0AtanP5_exact hBridge19
def q11EdgeS000G002082E0AtanSeries : QI := ⟨((765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Rat) / (1001 * 2 ^ 507)), ((765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G002082E0AtanShifted : QI := ⟨((765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Rat) / (1001 * 2 ^ 507)), ((765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G002082E0AtanPositive : QI := ⟨((62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219 : Rat) / (95462799072265625 * 2 ^ 507)), ((62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G002082E0AtanValue : QI := ⟨((862551259337 : Rat) / 549755813888), ((431275629669 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7946be803f223c8c : q11EdgeS000G002082E0AtanSeries.lo = N3.frac (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b7f848e3874c044 : q11EdgeS000G002082E0AtanSeries.hi = N3.frac (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanSeries_exact : atser q11EdgeS000G002082E0AtanRatio = q11EdgeS000G002082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082E0AtanRatio q11EdgeS000G002082E0AtanDown q11EdgeS000G002082E0AtanUp q11EdgeS000G002082E0AtanH0 q11EdgeS000G002082E0AtanP6 q11EdgeS000G002082E0AtanSeries
    q11EdgeS000G002082E0AtanDown_exact q11EdgeS000G002082E0AtanUp_exact q11EdgeS000G002082E0AtanH0_exact q11EdgeS000G002082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E0AtanDown = N3.frac (1003154865) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082E0AtanUp = N3.frac (2006309731) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082E0AtanH0 = N3.frac (194172871027920879325125452151496028854289691134123218362927654516768525469952216965021827384629978006538775376023584473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_64a73368350306cf
  have hBridge7 : q11EdgeS000G002082E0AtanP6 = N3.frac (1038522246916933705279223109959938120758047742356035276426382770103082339838898620610975574695030058837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d7769117f63ac5f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1003154865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1003154865 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (1003154865 : Int) * (194172871027920879325125452151496028854289691134123218362927654516768525469952216965021827384629978006538775376023584473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (194785460222676380930077514061097958373361079780543074010228212271535570404058977765997180972081788662102374329600263118828411145 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanH0) = N3.frac (194785460222676380930077514061097958373361079780543074010228212271535570404058977765997180972081788662102374329600263118828411145) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1003154865 : Int) * (1038522246916933705279223109959938120758047742356035276426382770103082339838898620610975574695030058837890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1041798644405453297333328846176741880937393080646723349658745690181083600704974467507689420151490294844466226806640625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanP6) = N3.frac (1041798644405453297333328846176741880937393080646723349658745690181083600704974467507689420151490294844466226806640625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1041798644405453297333328846176741880937393080646723349658745690181083600704974467507689420151490294844466226806640625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1041798644405453297333328846176741880937393080646723349658745690181083600704974467507689420151490294844466226806640625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanP6) / (13 : Rat)) = N3.frac (1041798644405453297333328846176741880937393080646723349658745690181083600704974467507689420151490294844466226806640625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((194785460222676380930077514061097958373361079780543074010228212271535570404058977765997180972081788662102374329600263118828411145 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1041798644405453297333328846176741880937393080646723349658745690181083600704974467507689420151490294844466226806640625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanH0) - ((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanP6) / (13 : Rat))) = N3.frac (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((194785460222676380930077514061097958373361079780543074010228212271535570404058977765997180972081788662102374329600263118828411145 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1041798644405453297333328846176741880937393080646723349658745690181083600704974467507689420151490294844466226806640625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (765313809483313326760147642389697625816991272815834818452219867632913512503576322291816889719186906804477501826774837741748942510386612671102392082205565 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanH0) + ((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanP6) / (13 : Rat))) = N3.frac (765313809483313326760147642389697625816991272815834818452219867632913512503576322291816889719186906804477501826774837741748942510386612671102392082205565) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2006309731 : Int) * 549755813888 - (1003154865 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G002082E0AtanUp - q11EdgeS000G002082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((765313809483313326760147642389697625816991272815834818452219867632913512503576322291816889719186906804477501826774837741748942510386612671102392082205565 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanH0) + ((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G002082E0AtanUp - q11EdgeS000G002082E0AtanDown)) = N3.frac (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082E0AtanSeries.lo = N3.frac (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7946be803f223c8c
  have hBridge52 : q11EdgeS000G002082E0AtanSeries.hi = N3.frac (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b7f848e3874c044
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanH0) - ((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanP6) / (13 : Rat))) = q11EdgeS000G002082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanH0) + ((q11EdgeS000G002082E0AtanDown * q11EdgeS000G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G002082E0AtanUp - q11EdgeS000G002082E0AtanDown)) = q11EdgeS000G002082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2847a758671ab21a : q11EdgeS000G002082E0AtanShifted.lo = N3.frac (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b36045f4671f70de : q11EdgeS000G002082E0AtanShifted.hi = N3.frac (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanShifted_exact : atanS q11EdgeS000G002082E0AtanReduced = q11EdgeS000G002082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082E0AtanReduced q11EdgeS000G002082E0AtanRatio q11EdgeS000G002082E0AtanIndex q11EdgeS000G002082E0AtanSeries q11EdgeS000G002082E0AtanShifted
    q11EdgeS000G002082E0AtanIndex_exact q11EdgeS000G002082E0AtanRatio_exact q11EdgeS000G002082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E0AtanSeries.lo = N3.frac (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7946be803f223c8c
  have hBridge5 : q11EdgeS000G002082E0AtanSeries.hi = N3.frac (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b7f848e3874c044
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082E0AtanSeries.lo) = N3.frac (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082E0AtanSeries.hi) = N3.frac (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082E0AtanShifted.lo = N3.frac (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2847a758671ab21a
  have hBridge17 : q11EdgeS000G002082E0AtanShifted.hi = N3.frac (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b36045f4671f70de
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082E0AtanSeries.lo) = q11EdgeS000G002082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082E0AtanSeries.hi) = q11EdgeS000G002082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_737e4f7eee1b6b6c : q11EdgeS000G002082E0AtanPositive.lo = N3.frac (62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e180282e4c683e4c : q11EdgeS000G002082E0AtanPositive.hi = N3.frac (62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E0AtanPositive_exact : atanP q11EdgeS000G002082E0AtanMagnitude = q11EdgeS000G002082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082E0AtanMagnitude q11EdgeS000G002082E0AtanReduced q11EdgeS000G002082E0AtanShifted q11EdgeS000G002082E0AtanPositive
    q11EdgeS000G002082E0AtanReduced_exact q11EdgeS000G002082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E0AtanMagnitude = N3.frac (3007999309695466939129) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (3007999309695466939129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3002510528920466939128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082E0AtanShifted.lo = N3.frac (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2847a758671ab21a
  have hBridge24 : q11EdgeS000G002082E0AtanShifted.hi = N3.frac (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b36045f4671f70de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (765313809864767220664726282967453830287567380244343942085964511432964307985143352389300457314453802454691791759756619730582930488700018878984175967898493 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082E0AtanShifted.hi) = N3.frac (62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (765313809483313326760147642389697465380000034376027029119577556414663848145041902696421042272350618917602993260706841557578239180881206623303463859549315 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082E0AtanShifted.lo) = N3.frac (62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082E0AtanPositive.lo = N3.frac (62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_737e4f7eee1b6b6c
  have hBridge46 : q11EdgeS000G002082E0AtanPositive.hi = N3.frac (62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e180282e4c683e4c
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082E0AtanShifted.hi) = q11EdgeS000G002082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082E0AtanShifted.lo) = q11EdgeS000G002082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082E0AtanValue_exact : atanI q11EdgeS000G002082E0AtanArgument = q11EdgeS000G002082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082E0AtanArgument q11EdgeS000G002082E0AtanMagnitude q11EdgeS000G002082E0AtanPositive q11EdgeS000G002082E0AtanValue
    q11EdgeS000G002082E0AtanMagnitude_exact q11EdgeS000G002082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E0AtanArgument = N3.frac (3007999309695466939129) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (3007999309695466939129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007999309695466939129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082E0AtanPositive.lo = N3.frac (62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_737e4f7eee1b6b6c
  have hBridge10 : q11EdgeS000G002082E0AtanPositive.hi = N3.frac (62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e180282e4c683e4c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1725102518674 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22880014007132433402705980515018240852661298433617861492912876662007465683637832234808196960696237439949770458192310441440825974521082195962343698314931749133473697234944 rfl
  have hInt13 : (62756259263325842847687376151475216764888198576443715660736281024353168410189070520361788203931819892019664354638127036533815943223032593772757933328568556719166855827219 : Int) * 1099511627776 < ((1725102518674 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17118325818356311859540148470875640389634339848719880868815329630280497331512060702669261076635672488126860044880048336393969848262502746010091068737868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G002082E0AtanPositive.lo) = N3.frac (1725102518674) 1099511627776 := root129_rdn_cert (1725102518674 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1725102518676 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22880014227025632052009687728356339732662475219918887439901971541172377964435331098643296363012800319034814279906363829376686884363854611569267232919303023354471207927807 rfl
  have hInt17 : (62756259263362221126038362975474654163084687642877045246178104651385956637897379429944878659022418369419252648709965130998132190841450228369298923713805792380261939818733 : Int) * 1099511627776 ≤ (1725102518676 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17118325598463113210236441257537541509633163062418854921826234751115585050714561838834161674319109609041816223165994948458108938419730330403167534133496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G002082E0AtanPositive.hi) = N3.frac (1725102518676) 1099511627776 := root129_rup_cert (1725102518676 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082E0AtanValue.lo = N3.frac (862551259337) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G002082E0AtanValue.hi = N3.frac (431275629669) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725102518674 : Int) * 549755813888 = (862551259337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082E0AtanPositive.lo) = q11EdgeS000G002082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725102518676 : Int) * 274877906944 = (431275629669 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082E0AtanPositive.hi) = q11EdgeS000G002082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082E0 : EV := ⟨⟨((-314876364581 : Rat) / 1099511627776), ((-314876364329 : Rat) / 1099511627776)⟩, ⟨((60344607535 : Rat) / 68719476736), ((1931027441329 : Rat) / 2199023255552)⟩, ⟨((862551259337 : Rat) / 549755813888), ((431275629669 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G002082E0AtU_exact : edge q11EdgeS000G002082E0U q11EdgeS000G002082Y = q11EdgeS000G002082E0 := by
  refine q11Edge082_exact q11EdgeS000G002082E0U q11EdgeS000G002082Y q11EdgeS000G002082E0LogArgument q11EdgeS000G002082E0AtanArgument q11EdgeS000G002082E0LogValue q11EdgeS000G002082E0AtanValue q11EdgeS000G002082E0
    q11EdgeS000G002082E0LogArgument_exact q11EdgeS000G002082E0AtanArgument_exact q11EdgeS000G002082E0LogValue_exact q11EdgeS000G002082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E0U = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (1250004595902350605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250004595902350604999 rfl
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (3007999309695466939129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007999309695466939129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082E0LogValue.lo = N3.frac (60344607535) (34359738368) := rfl
  have hBridge25 : q11EdgeS000G002082E0LogValue.hi = N3.frac (1931027441329) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (60344607535 : Int) * (68719476736 : Int) = (60344607535 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.lo) = N3.frac (60344607535) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1931027441329 : Int) * (2199023255552 : Int) = (1931027441329 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.hi) = N3.frac (1931027441329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082E0AtanValue.lo = N3.frac (862551259337) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G002082E0AtanValue.hi = N3.frac (431275629669) (274877906944) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((60344607535 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-8374869201 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.lo) - (1 : Rat)) = N3.frac (-8374869201) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85899661748004663328013025280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007999309695466939129 : Int) * (-8374869201 : Int) * (85899661748004663328013025280000 : Int) = (-25191600775397826757825203865929 : Int) * 1250004595902350605000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS000G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.lo) - (1 : Rat))) = N3.frac (-25191600775397826757825203865929) (85899661748004663328013025280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (862551259337 : Int) * (2147491543700116583200325632 : Int) = (14794858655315515144296875 : Int) * 250000919180470121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082E0AtanValue.lo) = N3.frac (14794858655315515144296875) (2147491543700116583200325632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85899661748004663328013025280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85899661748004663328013025280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25191600775397826757825203865929 : Int) * 2147491543700116583200325632 + (14794858655315515144296875 : Int) * 85899661748004663328013025280000) * (85899661748004663328013025280000 : Int) = (-24599806429185206152053328865929 : Int) * 85899661748004663328013025280000 * 2147491543700116583200325632 := rfl
  have hBridge57 : ((q11EdgeS000G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E0AtanValue.lo)) = N3.frac (-24599806429185206152053328865929) (85899661748004663328013025280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1931027441329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-267995814223 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.hi) - (1 : Rat)) = N3.frac (-267995814223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007999309695466939129 : Int) * (-267995814223 : Int) * (2748789175936149226496416808960000 : Int) = (-806131224184058600524053933431767 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.hi) - (1 : Rat))) = N3.frac (-806131224184058600524053933431767) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073745771850058291600162816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (431275629669 : Int) * (1073745771850058291600162816 : Int) = (7397429327666333792109375 : Int) * 250000919180470121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082E0AtanValue.hi) = N3.frac (7397429327666333792109375) (1073745771850058291600162816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073745771850058291600162816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-806131224184058600524053933431767 : Int) * 1073745771850058291600162816 + (7397429327666333792109375 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (-787193805105232786016253933431767 : Int) * 2748789175936149226496416808960000 * 1073745771850058291600162816 := rfl
  have hBridge77 : ((q11EdgeS000G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E0AtanValue.hi)) = N3.frac (-787193805105232786016253933431767) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85899661748004663328013025280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-314876364581 : Int) * 85899661748004663328013025280000 ≤ (-24599806429185206152053328865929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21360029737305152245006751236096 rfl
  have hInt80 : (-24599806429185206152053328865929 : Int) * 1099511627776 < ((-314876364581 : Int)+1) * 85899661748004663328013025280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64539632010699511083006274043903 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E0AtanValue.lo))) = N3.frac (-314876364581) 1099511627776 := root129_rdn_cert (-314876364581 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-314876364329 : Int)-1) * 2748789175936149226496416808960000 < (-787193805105232786016253933431767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1993593131398575836300088398839807 rfl
  have hInt84 : (-787193805105232786016253933431767 : Int) * 1099511627776 ≤ (-314876364329 : Int) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 755196044537573390196328410120192 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E0AtanValue.hi))) = N3.frac (-314876364329) 1099511627776 := root129_rup_cert (-314876364329 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082E0.g.lo = N3.frac (-314876364581) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-314876364581 : Int) * 1099511627776 = (-314876364581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E0AtanValue.lo))) = q11EdgeS000G002082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082E0.g.hi = N3.frac (-314876364329) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-314876364329 : Int) * 1099511627776 = (-314876364329 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E0AtanValue.hi))) = q11EdgeS000G002082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082E0.l.lo = N3.frac (60344607535) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (60344607535 : Int) * 68719476736 = (60344607535 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.lo) = q11EdgeS000G002082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082E0.l.hi = N3.frac (1931027441329) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1931027441329 : Int) * 2199023255552 = (1931027441329 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E0LogValue.hi) = q11EdgeS000G002082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082E0.a.lo = N3.frac (862551259337) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (862551259337 : Int) * 549755813888 = (862551259337 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G002082E0AtanValue.lo = q11EdgeS000G002082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082E0.a.hi = N3.frac (431275629669) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (431275629669 : Int) * 274877906944 = (431275629669 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G002082E0AtanValue.hi = q11EdgeS000G002082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082E0_exact : edge (q11EdgeS000G002082X) q11EdgeS000G002082Y = q11EdgeS000G002082E0 := by
  rw [q11EdgeS000G002082E0U_exact]
  exact q11EdgeS000G002082E0AtU_exact

end Li2Lean.P0.Q11Data
end
