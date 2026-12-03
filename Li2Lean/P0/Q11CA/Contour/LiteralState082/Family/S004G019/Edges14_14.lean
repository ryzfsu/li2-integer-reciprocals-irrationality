/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G019.Coordinates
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
def q11EdgeS004G019082E0U : Rat := ((476891340679392757849 : Rat) / 229218770443457005000)
def q11EdgeS004G019082E0LogArgument : Rat := ((258070581631495221799484774737669951106801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082E0AtanArgument : Rat := ((476891340679392757849 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082E0U_exact : q11EdgeS004G019082X = q11EdgeS004G019082E0U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082E0U = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (476891340679392757849 : Int) * 229218770443457005000 = (476891340679392757849 : Int) * 229218770443457005000 := rfl
  have hBridge6 : q11EdgeS004G019082X = q11EdgeS004G019082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G019082E0LogArgument_exact : q11EdgeS004G019082E0U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082E0LogArgument := by
  have hBridge1 : q11EdgeS004G019082E0U = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (476891340679392757849 : Int) * (476891340679392757849 : Int) * (52541244723610238664621815283570025000000 : Int) = (227425350814988645815384774737669951106801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082E0U * q11EdgeS004G019082E0U) = N3.frac (227425350814988645815384774737669951106801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0U ^ 2) = (q11EdgeS004G019082E0U * q11EdgeS004G019082E0U) := pow_two q11EdgeS004G019082E0U
  have hBridge8 : (q11EdgeS004G019082E0U ^ 2) = N3.frac (227425350814988645815384774737669951106801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt10 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35011558558000000 : Int) * (35011558558000000 : Int) * (2101649788944409546584872611342801 : Int) = (1225809232660263039364000000000000 : Int) * 45843754088691401 * 45843754088691401 := rfl
  have hBridge14 : (q11EdgeS004G019082Y * q11EdgeS004G019082Y) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G019082Y ^ 2) = (q11EdgeS004G019082Y * q11EdgeS004G019082Y) := pow_two q11EdgeS004G019082Y
  have hBridge16 : (q11EdgeS004G019082Y ^ 2) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := hBridge15.trans hBridge14
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((227425350814988645815384774737669951106801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (258070581631495221799484774737669951106801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082E0U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (258070581631495221799484774737669951106801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082E0LogArgument = N3.frac (258070581631495221799484774737669951106801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258070581631495221799484774737669951106801 : Int) * 52541244723610238664621815283570025000000 = (258070581631495221799484774737669951106801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082E0U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082E0AtanArgument_exact : q11EdgeS004G019082E0U / q11EdgeS004G019082Y = q11EdgeS004G019082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G019082E0U = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (476891340679392757849 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (476891340679392757849 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082E0U / q11EdgeS004G019082Y) = N3.frac (476891340679392757849) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082E0AtanArgument = N3.frac (476891340679392757849) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (476891340679392757849 : Int) * 175057792790000000000 = (476891340679392757849 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082E0U / q11EdgeS004G019082Y) = q11EdgeS004G019082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082E0LogK : Int := 2
def q11EdgeS004G019082E0LogDown : Rat := ((1350137433855 : Rat) / 1099511627776)
def q11EdgeS004G019082E0LogUp : Rat := ((5273974351 : Rat) / 4294967296)
def q11EdgeS004G019082E0LogY : Rat := ((250625806079 : Rat) / 2449649061631)
theorem q11EdgeS004G019082E0LogK_exact : logRed q11EdgeS004G019082E0LogArgument = q11EdgeS004G019082E0LogK := by
  have hBridge1 : q11EdgeS004G019082E0LogArgument = N3.frac (258070581631495221799484774737669951106801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7446800606905778048063309543374748133201 : Int) * 258070581631495221799484774737669951106801 + (-36576982026738214650487230562512868809941 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082E0LogArgument.num = (258070581631495221799484774737669951106801 : Int) ∧ q11EdgeS004G019082E0LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (7446800606905778048063309543374748133201) (-36576982026738214650487230562512868809941) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 258070581631495221799484774737669951106801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (258070581631495221799484774737669951106801 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 258070581631495221799484774737669951106801 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210164978894440954658487261134280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258070581631495221799484774737669951106801 : Int) * 1 * (210164978894440954658487261134280100000000 : Int) = (258070581631495221799484774737669951106801 : Int) * 52541244723610238664621815283570025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082E0LogArgument / pow2z (2 : Int)) = N3.frac (258070581631495221799484774737669951106801) (210164978894440954658487261134280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (210164978894440954658487261134280100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210164978894440954658487261134280099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (258070581631495221799484774737669951106801 : Int) * 3 ≤ (4 : Int) * 210164978894440954658487261134280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66448170683278153235494720324110546679597 rfl
  have hBridge42 : (q11EdgeS004G019082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (210164978894440954658487261134280100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210164978894440954658487261134280099999999 rfl
  have hInt45 : (2 : Int) * 210164978894440954658487261134280100000000 ≤ (258070581631495221799484774737669951106801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353881787105603756081479801944449653320403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G019082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 258070581631495221799484774737669951106801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G019082E0LogDown_exact : rdn (q11EdgeS004G019082E0LogArgument / pow2z q11EdgeS004G019082E0LogK) = q11EdgeS004G019082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G019082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E0LogArgument = N3.frac (258070581631495221799484774737669951106801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210164978894440954658487261134280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (258070581631495221799484774737669951106801 : Int) * 1 * (210164978894440954658487261134280100000000 : Int) = (258070581631495221799484774737669951106801 : Int) * 52541244723610238664621815283570025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E0LogArgument / pow2z q11EdgeS004G019082E0LogK) = N3.frac (258070581631495221799484774737669951106801) (210164978894440954658487261134280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210164978894440954658487261134280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1350137433855 : Int) * 210164978894440954658487261134280100000000 ≤ (258070581631495221799484774737669951106801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13651662091265905899960540088314834104576 rfl
  have hInt18 : (258070581631495221799484774737669951106801 : Int) * 1099511627776 < ((1350137433855 : Int)+1) * 210164978894440954658487261134280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196513316803175048758526721045965265895423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082E0LogArgument / pow2z q11EdgeS004G019082E0LogK)) = N3.frac (1350137433855) 1099511627776 := root129_rdn_cert (1350137433855 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082E0LogDown = N3.frac (1350137433855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1350137433855 : Int) * 1099511627776 = (1350137433855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082E0LogArgument / pow2z q11EdgeS004G019082E0LogK)) = q11EdgeS004G019082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082E0LogUp_exact : rup (q11EdgeS004G019082E0LogArgument / pow2z q11EdgeS004G019082E0LogK) = q11EdgeS004G019082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G019082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E0LogArgument = N3.frac (258070581631495221799484774737669951106801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210164978894440954658487261134280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (258070581631495221799484774737669951106801 : Int) * 1 * (210164978894440954658487261134280100000000 : Int) = (258070581631495221799484774737669951106801 : Int) * 52541244723610238664621815283570025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E0LogArgument / pow2z q11EdgeS004G019082E0LogK) = N3.frac (258070581631495221799484774737669951106801) (210164978894440954658487261134280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210164978894440954658487261134280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1350137433856 : Int)-1) * 210164978894440954658487261134280100000000 < (258070581631495221799484774737669951106801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13651662091265905899960540088314834104575 rfl
  have hInt18 : (258070581631495221799484774737669951106801 : Int) * 1099511627776 ≤ (1350137433856 : Int) * 210164978894440954658487261134280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196513316803175048758526721045965265895424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082E0LogArgument / pow2z q11EdgeS004G019082E0LogK)) = N3.frac (1350137433856) 1099511627776 := root129_rup_cert (1350137433856 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082E0LogUp = N3.frac (5273974351) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1350137433856 : Int) * 4294967296 = (5273974351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082E0LogArgument / pow2z q11EdgeS004G019082E0LogK)) = q11EdgeS004G019082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082E0LogY_exact : logCoordinate q11EdgeS004G019082E0LogDown = q11EdgeS004G019082E0LogY := by
  have hBridge1 : q11EdgeS004G019082E0LogDown = N3.frac (1350137433855) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1350137433855 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (250625806079 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082E0LogDown - (1 : Rat)) = N3.frac (250625806079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1350137433855 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2449649061631 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082E0LogDown + (1 : Rat)) = N3.frac (2449649061631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (250625806079 : Int) * 1099511627776 * (2449649061631 : Int) = (250625806079 : Int) * 1099511627776 * (2449649061631 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082E0LogDown - (1 : Rat)) / (q11EdgeS004G019082E0LogDown + (1 : Rat))) = N3.frac (250625806079) (2449649061631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082E0LogDown = ((q11EdgeS004G019082E0LogDown - (1 : Rat)) / (q11EdgeS004G019082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082E0LogDown = N3.frac (250625806079) (2449649061631) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt23 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250625806079 : Int) * 2449649061631 = (250625806079 : Int) * 2449649061631 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082E0LogDown = q11EdgeS004G019082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082E0LogH0 : Rat := ((2459639820614500830066260571617288075345667654829161702580816333109526067934296330819089930573242102388400219287091986559597508 : Rat) / 2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315)
def q11EdgeS004G019082E0LogH1 : Rat := ((137012365885518241878343133511342088851438068960978087972062256508611394728355771900913453455557761673 : Rat) / 408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915)
def q11EdgeS004G019082E0LogH2 : Rat := ((13715931159713391231714629876025436461684069386989451151493188290362788450848 : Rat) / 68066556920015116495648092322226274229116134105194151184506160939465965683515)
def q11EdgeS004G019082E0LogH3 : Rat := ((326745400778633005583838162022911396870499812692269 : Rat) / 2268590115393956041083260866995982291498212006313023)
def q11EdgeS004G019082E0LogH4 : Rat := ((6052173220790978529124540 : Rat) / 54007024726346749527421449)
def q11EdgeS004G019082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082E0LogP1 : Rat := ((62813294672748513354241 : Rat) / 6000780525149638836380161)
def q11EdgeS004G019082E0LogP2 : Rat := ((3945509987645536767356294380049381112752686081 : Rat) / 36009366911015175255289855031682258595209714385921)
def q11EdgeS004G019082E0LogP3 : Rat := ((247830481488251447368605156503906085726920707753288526511171823019521 : Rat) / 216084307682587671414755848641988172155924235254584606934940193458622113281)
def q11EdgeS004G019082E0LogP4 : Rat := ((15567049062610683694576627845602428000591431240332017606495575509425743055899940480531138561 : Rat) / 1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241)
def q11EdgeS004G019082E0LogP5 : Rat := ((977817639954898396632316310822455667448927995621257864362602559238930783726686684797349163517709666873540847987201 : Rat) / 7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801)
def q11EdgeS004G019082E0LogP6 : Rat := ((61419947554698543339004676328424458414316963720535113475067718694993947231532576027472368801133545519600574694206319281192499313947069441 : Rat) / 46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961)
theorem q11EdgeS004G019082E0LogH6_exact : hsum (q11EdgeS004G019082E0LogY ^ 2) 6 0 = q11EdgeS004G019082E0LogH6 := by
  have hBridge1 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt2 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge6 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge8 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082E0LogH5_exact : hsum (q11EdgeS004G019082E0LogY ^ 2) 5 1 = q11EdgeS004G019082E0LogH5 := by
  have hBridge1 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt2 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge6 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge8 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62813294672748513354241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6000780525149638836380161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH6)) = q11EdgeS004G019082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 5 0 q11EdgeS004G019082E0LogH6 q11EdgeS004G019082E0LogH5 q11EdgeS004G019082E0LogH6_exact hBridge32
theorem q11EdgeS004G019082E0LogH4_exact : hsum (q11EdgeS004G019082E0LogY ^ 2) 4 2 = q11EdgeS004G019082E0LogH4 := by
  have hBridge1 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt2 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge6 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge8 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E0LogH4 = N3.frac (6052173220790978529124540) (54007024726346749527421449) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62813294672748513354241 : Int) * (1 : Int) * (6000780525149638836380161 : Int) = (5710299515704410304931 : Int) * 6000780525149638836380161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH5) = N3.frac (5710299515704410304931) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54007024726346749527421449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6000780525149638836380161 + (5710299515704410304931 : Int) * 9) * (54007024726346749527421449 : Int) = (6052173220790978529124540 : Int) * 9 * 6000780525149638836380161 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH5)) = N3.frac (6052173220790978529124540) (54007024726346749527421449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54007024726346749527421449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54007024726346749527421449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6052173220790978529124540 : Int) * 54007024726346749527421449 = (6052173220790978529124540 : Int) * 54007024726346749527421449 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH5)) = q11EdgeS004G019082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 4 1 q11EdgeS004G019082E0LogH5 q11EdgeS004G019082E0LogH4 q11EdgeS004G019082E0LogH5_exact hBridge32
theorem q11EdgeS004G019082E0LogH3_exact : hsum (q11EdgeS004G019082E0LogY ^ 2) 3 3 = q11EdgeS004G019082E0LogH3 := by
  have hBridge1 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt2 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge6 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge8 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E0LogH3 = N3.frac (326745400778633005583838162022911396870499812692269) (2268590115393956041083260866995982291498212006313023) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E0LogH4 = N3.frac (6052173220790978529124540) (54007024726346749527421449) := rfl
  have hInt19 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54007024726346749527421449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324084302199136577297608695285140327356887429473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62813294672748513354241 : Int) * (6052173220790978529124540 : Int) * (324084302199136577297608695285140327356887429473289 : Int) = (380156939928061183747066676824438501944626174140 : Int) * 6000780525149638836380161 * 54007024726346749527421449 := rfl
  have hBridge23 : ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH4) = N3.frac (380156939928061183747066676824438501944626174140) (324084302199136577297608695285140327356887429473289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324084302199136577297608695285140327356887429473289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2268590115393956041083260866995982291498212006313023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324084302199136577297608695285140327356887429473289 + (380156939928061183747066676824438501944626174140 : Int) * 7) * (2268590115393956041083260866995982291498212006313023 : Int) = (326745400778633005583838162022911396870499812692269 : Int) * 7 * 324084302199136577297608695285140327356887429473289 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH4)) = N3.frac (326745400778633005583838162022911396870499812692269) (2268590115393956041083260866995982291498212006313023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2268590115393956041083260866995982291498212006313023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2268590115393956041083260866995982291498212006313023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326745400778633005583838162022911396870499812692269 : Int) * 2268590115393956041083260866995982291498212006313023 = (326745400778633005583838162022911396870499812692269 : Int) * 2268590115393956041083260866995982291498212006313023 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH4)) = q11EdgeS004G019082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 3 2 q11EdgeS004G019082E0LogH4 q11EdgeS004G019082E0LogH3 q11EdgeS004G019082E0LogH4_exact hBridge32
theorem q11EdgeS004G019082E0LogH2_exact : hsum (q11EdgeS004G019082E0LogY ^ 2) 2 4 = q11EdgeS004G019082E0LogH2 := by
  have hBridge1 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt2 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge6 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge8 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E0LogH2 = N3.frac (13715931159713391231714629876025436461684069386989451151493188290362788450848) (68066556920015116495648092322226274229116134105194151184506160939465965683515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E0LogH3 = N3.frac (326745400778633005583838162022911396870499812692269) (2268590115393956041083260866995982291498212006313023) := rfl
  have hInt19 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2268590115393956041083260866995982291498212006313023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13613311384003023299129618464445254845823226821038830236901232187893193136703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62813294672748513354241 : Int) * (326745400778633005583838162022911396870499812692269 : Int) * (13613311384003023299129618464445254845823226821038830236901232187893193136703 : Int) = (20523955142073586517002282316036323172168513190124182918391220493919062829 : Int) * 6000780525149638836380161 * 2268590115393956041083260866995982291498212006313023 := rfl
  have hBridge23 : ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH3) = N3.frac (20523955142073586517002282316036323172168513190124182918391220493919062829) (13613311384003023299129618464445254845823226821038830236901232187893193136703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13613311384003023299129618464445254845823226821038830236901232187893193136703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68066556920015116495648092322226274229116134105194151184506160939465965683515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13613311384003023299129618464445254845823226821038830236901232187893193136703 + (20523955142073586517002282316036323172168513190124182918391220493919062829 : Int) * 5) * (68066556920015116495648092322226274229116134105194151184506160939465965683515 : Int) = (13715931159713391231714629876025436461684069386989451151493188290362788450848 : Int) * 5 * 13613311384003023299129618464445254845823226821038830236901232187893193136703 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH3)) = N3.frac (13715931159713391231714629876025436461684069386989451151493188290362788450848) (68066556920015116495648092322226274229116134105194151184506160939465965683515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68066556920015116495648092322226274229116134105194151184506160939465965683515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68066556920015116495648092322226274229116134105194151184506160939465965683515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13715931159713391231714629876025436461684069386989451151493188290362788450848 : Int) * 68066556920015116495648092322226274229116134105194151184506160939465965683515 = (13715931159713391231714629876025436461684069386989451151493188290362788450848 : Int) * 68066556920015116495648092322226274229116134105194151184506160939465965683515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH3)) = q11EdgeS004G019082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 2 3 q11EdgeS004G019082E0LogH3 q11EdgeS004G019082E0LogH2 q11EdgeS004G019082E0LogH3_exact hBridge32
theorem q11EdgeS004G019082E0LogH1_exact : hsum (q11EdgeS004G019082E0LogY ^ 2) 1 5 = q11EdgeS004G019082E0LogH1 := by
  have hBridge1 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt2 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge6 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge8 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E0LogH1 = N3.frac (137012365885518241878343133511342088851438068960978087972062256508611394728355771900913453455557761673) (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E0LogH2 = N3.frac (13715931159713391231714629876025436461684069386989451151493188290362788450848) (68066556920015116495648092322226274229116134105194151184506160939465965683515) := rfl
  have hInt19 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68066556920015116495648092322226274229116134105194151184506160939465965683515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62813294672748513354241 : Int) * (13715931159713391231714629876025436461684069386989451151493188290362788450848 : Int) * (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 : Int) = (861542825646210496141007797775256404701390117208433963586781407649625514949596647319970132640846368 : Int) * 6000780525149638836380161 * 68066556920015116495648092322226274229116134105194151184506160939465965683515 := rfl
  have hBridge23 : ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH2) = N3.frac (861542825646210496141007797775256404701390117208433963586781407649625514949596647319970132640846368) (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 + (861542825646210496141007797775256404701390117208433963586781407649625514949596647319970132640846368 : Int) * 3) * (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 : Int) = (137012365885518241878343133511342088851438068960978087972062256508611394728355771900913453455557761673 : Int) * 3 * 408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH2)) = N3.frac (137012365885518241878343133511342088851438068960978087972062256508611394728355771900913453455557761673) (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137012365885518241878343133511342088851438068960978087972062256508611394728355771900913453455557761673 : Int) * 408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 = (137012365885518241878343133511342088851438068960978087972062256508611394728355771900913453455557761673 : Int) * 408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH2)) = q11EdgeS004G019082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 1 4 q11EdgeS004G019082E0LogH2 q11EdgeS004G019082E0LogH1 q11EdgeS004G019082E0LogH2_exact hBridge32
theorem q11EdgeS004G019082E0LogH0_exact : hsum (q11EdgeS004G019082E0LogY ^ 2) 0 6 = q11EdgeS004G019082E0LogH0 := by
  have hBridge1 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt2 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge6 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge8 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E0LogH0 = N3.frac (2459639820614500830066260571617288075345667654829161702580816333109526067934296330819089930573242102388400219287091986559597508) (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E0LogH1 = N3.frac (137012365885518241878343133511342088851438068960978087972062256508611394728355771900913453455557761673) (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915) := rfl
  have hInt19 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62813294672748513354241 : Int) * (137012365885518241878343133511342088851438068960978087972062256508611394728355771900913453455557761673 : Int) * (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 : Int) = (8606198112177493130097202439810720456341510615748362869258746999972728539726454543233409181733451765820759278669379301805193 : Int) * 6000780525149638836380161 * 408452469179616094146606377140700497340210036531308962025426425302885307640218525760780449968750745915 := rfl
  have hBridge23 : ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH1) = N3.frac (8606198112177493130097202439810720456341510615748362869258746999972728539726454543233409181733451765820759278669379301805193) (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 + (8606198112177493130097202439810720456341510615748362869258746999972728539726454543233409181733451765820759278669379301805193 : Int) * 1) * (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 : Int) = (2459639820614500830066260571617288075345667654829161702580816333109526067934296330819089930573242102388400219287091986559597508 : Int) * 1 * 2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH1)) = N3.frac (2459639820614500830066260571617288075345667654829161702580816333109526067934296330819089930573242102388400219287091986559597508) (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2459639820614500830066260571617288075345667654829161702580816333109526067934296330819089930573242102388400219287091986559597508 : Int) * 2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 = (2459639820614500830066260571617288075345667654829161702580816333109526067934296330819089930573242102388400219287091986559597508 : Int) * 2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082E0LogY ^ 2) * q11EdgeS004G019082E0LogH1)) = q11EdgeS004G019082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 0 5 q11EdgeS004G019082E0LogH1 q11EdgeS004G019082E0LogH0 q11EdgeS004G019082E0LogH1_exact hBridge32
theorem q11EdgeS004G019082E0LogP0_exact : (q11EdgeS004G019082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082E0LogP0 := by
  have hBridge1 : q11EdgeS004G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082E0LogP1_exact : (q11EdgeS004G019082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082E0LogP1 := by
  have hBridge1 : q11EdgeS004G019082E0LogP1 = N3.frac (62813294672748513354241) (6000780525149638836380161) := rfl
  have hBridge2 : q11EdgeS004G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt4 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge8 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge10 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (62813294672748513354241 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 1 * 6000780525149638836380161 := rfl
  have hBridge15 : (q11EdgeS004G019082E0LogP0 * (q11EdgeS004G019082E0LogY ^ 2)) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62813294672748513354241 : Int) * 6000780525149638836380161 = (62813294672748513354241 : Int) * 6000780525149638836380161 := rfl
  have hBridge19 : (q11EdgeS004G019082E0LogP0 * (q11EdgeS004G019082E0LogY ^ 2)) = q11EdgeS004G019082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 0 q11EdgeS004G019082E0LogP0 q11EdgeS004G019082E0LogP1 q11EdgeS004G019082E0LogP0_exact hBridge19
theorem q11EdgeS004G019082E0LogP2_exact : (q11EdgeS004G019082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082E0LogP2 := by
  have hBridge1 : q11EdgeS004G019082E0LogP2 = N3.frac (3945509987645536767356294380049381112752686081) (36009366911015175255289855031682258595209714385921) := rfl
  have hBridge2 : q11EdgeS004G019082E0LogP1 = N3.frac (62813294672748513354241) (6000780525149638836380161) := rfl
  have hBridge3 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt4 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge8 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge10 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge9.trans hBridge8
  have hInt11 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009366911015175255289855031682258595209714385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62813294672748513354241 : Int) * (62813294672748513354241 : Int) * (36009366911015175255289855031682258595209714385921 : Int) = (3945509987645536767356294380049381112752686081 : Int) * 6000780525149638836380161 * 6000780525149638836380161 := rfl
  have hBridge15 : (q11EdgeS004G019082E0LogP1 * (q11EdgeS004G019082E0LogY ^ 2)) = N3.frac (3945509987645536767356294380049381112752686081) (36009366911015175255289855031682258595209714385921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36009366911015175255289855031682258595209714385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36009366911015175255289855031682258595209714385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3945509987645536767356294380049381112752686081 : Int) * 36009366911015175255289855031682258595209714385921 = (3945509987645536767356294380049381112752686081 : Int) * 36009366911015175255289855031682258595209714385921 := rfl
  have hBridge19 : (q11EdgeS004G019082E0LogP1 * (q11EdgeS004G019082E0LogY ^ 2)) = q11EdgeS004G019082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 1 q11EdgeS004G019082E0LogP1 q11EdgeS004G019082E0LogP2 q11EdgeS004G019082E0LogP1_exact hBridge19
theorem q11EdgeS004G019082E0LogP3_exact : (q11EdgeS004G019082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082E0LogP3 := by
  have hBridge1 : q11EdgeS004G019082E0LogP3 = N3.frac (247830481488251447368605156503906085726920707753288526511171823019521) (216084307682587671414755848641988172155924235254584606934940193458622113281) := rfl
  have hBridge2 : q11EdgeS004G019082E0LogP2 = N3.frac (3945509987645536767356294380049381112752686081) (36009366911015175255289855031682258595209714385921) := rfl
  have hBridge3 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt4 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge8 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge10 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge9.trans hBridge8
  have hInt11 : (36009366911015175255289855031682258595209714385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (216084307682587671414755848641988172155924235254584606934940193458622113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3945509987645536767356294380049381112752686081 : Int) * (62813294672748513354241 : Int) * (216084307682587671414755848641988172155924235254584606934940193458622113281 : Int) = (247830481488251447368605156503906085726920707753288526511171823019521 : Int) * 36009366911015175255289855031682258595209714385921 * 6000780525149638836380161 := rfl
  have hBridge15 : (q11EdgeS004G019082E0LogP2 * (q11EdgeS004G019082E0LogY ^ 2)) = N3.frac (247830481488251447368605156503906085726920707753288526511171823019521) (216084307682587671414755848641988172155924235254584606934940193458622113281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (216084307682587671414755848641988172155924235254584606934940193458622113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (216084307682587671414755848641988172155924235254584606934940193458622113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247830481488251447368605156503906085726920707753288526511171823019521 : Int) * 216084307682587671414755848641988172155924235254584606934940193458622113281 = (247830481488251447368605156503906085726920707753288526511171823019521 : Int) * 216084307682587671414755848641988172155924235254584606934940193458622113281 := rfl
  have hBridge19 : (q11EdgeS004G019082E0LogP2 * (q11EdgeS004G019082E0LogY ^ 2)) = q11EdgeS004G019082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 2 q11EdgeS004G019082E0LogP2 q11EdgeS004G019082E0LogP3 q11EdgeS004G019082E0LogP2_exact hBridge19
theorem q11EdgeS004G019082E0LogP4_exact : (q11EdgeS004G019082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082E0LogP4 := by
  have hBridge1 : q11EdgeS004G019082E0LogP4 = N3.frac (15567049062610683694576627845602428000591431240332017606495575509425743055899940480531138561) (1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241) := rfl
  have hBridge2 : q11EdgeS004G019082E0LogP3 = N3.frac (247830481488251447368605156503906085726920707753288526511171823019521) (216084307682587671414755848641988172155924235254584606934940193458622113281) := rfl
  have hBridge3 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt4 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge8 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge10 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge9.trans hBridge8
  have hInt11 : (216084307682587671414755848641988172155924235254584606934940193458622113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247830481488251447368605156503906085726920707753288526511171823019521 : Int) * (62813294672748513354241 : Int) * (1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241 : Int) = (15567049062610683694576627845602428000591431240332017606495575509425743055899940480531138561 : Int) * 216084307682587671414755848641988172155924235254584606934940193458622113281 * 6000780525149638836380161 := rfl
  have hBridge15 : (q11EdgeS004G019082E0LogP3 * (q11EdgeS004G019082E0LogY ^ 2)) = N3.frac (15567049062610683694576627845602428000591431240332017606495575509425743055899940480531138561) (1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15567049062610683694576627845602428000591431240332017606495575509425743055899940480531138561 : Int) * 1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241 = (15567049062610683694576627845602428000591431240332017606495575509425743055899940480531138561 : Int) * 1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241 := rfl
  have hBridge19 : (q11EdgeS004G019082E0LogP3 * (q11EdgeS004G019082E0LogY ^ 2)) = q11EdgeS004G019082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 3 q11EdgeS004G019082E0LogP3 q11EdgeS004G019082E0LogP4 q11EdgeS004G019082E0LogP3_exact hBridge19
theorem q11EdgeS004G019082E0LogP5_exact : (q11EdgeS004G019082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082E0LogP5 := by
  have hBridge1 : q11EdgeS004G019082E0LogP5 = N3.frac (977817639954898396632316310822455667448927995621257864362602559238930783726686684797349163517709666873540847987201) (7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801) := rfl
  have hBridge2 : q11EdgeS004G019082E0LogP4 = N3.frac (15567049062610683694576627845602428000591431240332017606495575509425743055899940480531138561) (1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241) := rfl
  have hBridge3 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt4 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge8 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge10 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge9.trans hBridge8
  have hInt11 : (1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15567049062610683694576627845602428000591431240332017606495575509425743055899940480531138561 : Int) * (62813294672748513354241 : Int) * (7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801 : Int) = (977817639954898396632316310822455667448927995621257864362602559238930783726686684797349163517709666873540847987201 : Int) * 1296674505332114584592401197272065070921301703273996704842623572390112087746725478605652222123018241 * 6000780525149638836380161 := rfl
  have hBridge15 : (q11EdgeS004G019082E0LogP4 * (q11EdgeS004G019082E0LogY ^ 2)) = N3.frac (977817639954898396632316310822455667448927995621257864362602559238930783726686684797349163517709666873540847987201) (7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (977817639954898396632316310822455667448927995621257864362602559238930783726686684797349163517709666873540847987201 : Int) * 7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801 = (977817639954898396632316310822455667448927995621257864362602559238930783726686684797349163517709666873540847987201 : Int) * 7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801 := rfl
  have hBridge19 : (q11EdgeS004G019082E0LogP4 * (q11EdgeS004G019082E0LogY ^ 2)) = q11EdgeS004G019082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 4 q11EdgeS004G019082E0LogP4 q11EdgeS004G019082E0LogP5 q11EdgeS004G019082E0LogP4_exact hBridge19
theorem q11EdgeS004G019082E0LogP6_exact : (q11EdgeS004G019082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082E0LogP6 := by
  have hBridge1 : q11EdgeS004G019082E0LogP6 = N3.frac (61419947554698543339004676328424458414316963720535113475067718694993947231532576027472368801133545519600574694206319281192499313947069441) (46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961) := rfl
  have hBridge2 : q11EdgeS004G019082E0LogP5 = N3.frac (977817639954898396632316310822455667448927995621257864362602559238930783726686684797349163517709666873540847987201) (7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801) := rfl
  have hBridge3 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hInt4 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge8 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge10 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge9.trans hBridge8
  have hInt11 : (7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (977817639954898396632316310822455667448927995621257864362602559238930783726686684797349163517709666873540847987201 : Int) * (62813294672748513354241 : Int) * (46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961 : Int) = (61419947554698543339004676328424458414316963720535113475067718694993947231532576027472368801133545519600574694206319281192499313947069441 : Int) * 7781059119054994720432264664055483666315321092740994729243039955903343934585936115161449274258757621024061777804516213516801 * 6000780525149638836380161 := rfl
  have hBridge15 : (q11EdgeS004G019082E0LogP5 * (q11EdgeS004G019082E0LogY ^ 2)) = N3.frac (61419947554698543339004676328424458414316963720535113475067718694993947231532576027472368801133545519600574694206319281192499313947069441) (46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61419947554698543339004676328424458414316963720535113475067718694993947231532576027472368801133545519600574694206319281192499313947069441 : Int) * 46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961 = (61419947554698543339004676328424458414316963720535113475067718694993947231532576027472368801133545519600574694206319281192499313947069441 : Int) * 46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961 := rfl
  have hBridge19 : (q11EdgeS004G019082E0LogP5 * (q11EdgeS004G019082E0LogY ^ 2)) = q11EdgeS004G019082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0LogY ^ 2) 5 q11EdgeS004G019082E0LogP5 q11EdgeS004G019082E0LogP6 q11EdgeS004G019082E0LogP5_exact hBridge19
def q11EdgeS004G019082E0LogPositive : QI := ⟨((437505199775 : Rat) / 274877906944), ((1750020799103 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082E0LogPositive_exact : logPos q11EdgeS004G019082E0LogArgument q11EdgeS004G019082E0LogK = q11EdgeS004G019082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082E0LogArgument q11EdgeS004G019082E0LogK q11EdgeS004G019082E0LogDown q11EdgeS004G019082E0LogUp q11EdgeS004G019082E0LogY q11EdgeS004G019082E0LogH0 q11EdgeS004G019082E0LogP6 q11EdgeS004G019082E0LogPositive
    q11EdgeS004G019082E0LogDown_exact q11EdgeS004G019082E0LogUp_exact q11EdgeS004G019082E0LogY_exact q11EdgeS004G019082E0LogH0_exact q11EdgeS004G019082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E0LogDown = N3.frac (1350137433855) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082E0LogUp = N3.frac (5273974351) (4294967296) := rfl
  have hBridge6 : q11EdgeS004G019082E0LogY = N3.frac (250625806079) (2449649061631) := rfl
  have hBridge7 : q11EdgeS004G019082E0LogH0 = N3.frac (2459639820614500830066260571617288075345667654829161702580816333109526067934296330819089930573242102388400219287091986559597508) (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315) := rfl
  have hBridge8 : q11EdgeS004G019082E0LogP6 = N3.frac (61419947554698543339004676328424458414316963720535113475067718694993947231532576027472368801133545519600574694206319281192499313947069441) (46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1350137433855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1350137433854 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2449649061631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2449649061630 rfl
  have hInt15 : (0 : Int) * 2449649061631 ≤ (250625806079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250625806079 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G019082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (250625806079 : Int) * (2459639820614500830066260571617288075345667654829161702580816333109526067934296330819089930573242102388400219287091986559597508 : Int) * (6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 : Int) = (616449212705516231651571154742838132575462442551996188745153148127423947369696332321186464171110948459513456098087791851320559416299651132 : Int) * 2449649061631 * 2451033622502323336936163369177477354889326144213413339711557586109553339394569876275856521391508650622579460008422607257792315 := rfl
  have hBridge21 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0) = N3.frac (616449212705516231651571154742838132575462442551996188745153148127423947369696332321186464171110948459513456098087791851320559416299651132) (6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (616449212705516231651571154742838132575462442551996188745153148127423947369696332321186464171110948459513456098087791851320559416299651132 : Int) * (6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 : Int) = (1232898425411032463303142309485676265150924885103992377490306296254847894739392664642372928342221896919026912196175583702641118832599302264 : Int) * 1 * 6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) = N3.frac (1232898425411032463303142309485676265150924885103992377490306296254847894739392664642372928342221896919026912196175583702641118832599302264) (6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (114380062500788555441073778514063625840833125325280649519934101392119020398198643650980403971768496451641527300610904932957801225474198160812187580851800616731391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250625806079 : Int) * (61419947554698543339004676328424458414316963720535113475067718694993947231532576027472368801133545519600574694206319281192499313947069441 : Int) * (114380062500788555441073778514063625840833125325280649519934101392119020398198643650980403971768496451641527300610904932957801225474198160812187580851800616731391 : Int) = (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839 : Int) * 2449649061631 * 46692428026663217354728383423420509253368021104638313823723391441885218022406790406310252791506581823885537443413871439507247992346249256330396584961 := rfl
  have hBridge31 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) = N3.frac (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839) (114380062500788555441073778514063625840833125325280649519934101392119020398198643650980403971768496451641527300610904932957801225474198160812187580851800616731391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2449649061631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250625806079 : Int) * (250625806079 : Int) * (6000780525149638836380161 : Int) = (62813294672748513354241 : Int) * 2449649061631 * 2449649061631 := rfl
  have hBridge36 : (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) = N3.frac (62813294672748513354241) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G019082E0LogY ^ 2) = (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogY) := pow_two q11EdgeS004G019082E0LogY
  have hBridge38 : (q11EdgeS004G019082E0LogY ^ 2) = N3.frac (62813294672748513354241) (6000780525149638836380161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6000780525149638836380161 - (62813294672748513354241 : Int) * 1) * (6000780525149638836380161 : Int) = (5937967230476890323025920 : Int) * 1 * 6000780525149638836380161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2)) = N3.frac (5937967230476890323025920) (6000780525149638836380161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (114380062500788555441073778514063625840833125325280649519934101392119020398198643650980403971768496451641527300610904932957801225474198160812187580851800616731391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6000780525149638836380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (113182786822993246499946561059117624101995917594797677228475969856406944064201665299453306405846208905897554607019990871047752986853066936685022549442483999211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5937967230476890323025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839 : Int) * 6000780525149638836380161 * (113182786822993246499946561059117624101995917594797677228475969856406944064201665299453306405846208905897554607019990871047752986853066936685022549442483999211520 : Int) = (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839 : Int) * 114380062500788555441073778514063625840833125325280649519934101392119020398198643650980403971768496451641527300610904932957801225474198160812187580851800616731391 * (5937967230476890323025920 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))) = N3.frac (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839) (113182786822993246499946561059117624101995917594797677228475969856406944064201665299453306405846208905897554607019990871047752986853066936685022549442483999211520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (113182786822993246499946561059117624101995917594797677228475969856406944064201665299453306405846208905897554607019990871047752986853066936685022549442483999211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (56591393411496623249973280529558812050997958797398838614237984928203472032100832649726653202923104452948777303509995435523876493426533468342511274721241999605760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839 : Int) * (56591393411496623249973280529558812050997958797398838614237984928203472032100832649726653202923104452948777303509995435523876493426533468342511274721241999605760 : Int) = (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839 : Int) * 1 * 113182786822993246499946561059117624101995917594797677228475969856406944064201665299453306405846208905897554607019990871047752986853066936685022549442483999211520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2)))) = N3.frac (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839) (56591393411496623249973280529558812050997958797398838614237984928203472032100832649726653202923104452948777303509995435523876493426533468342511274721241999605760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G019082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G019082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G019082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((5273974351 : Int) * 1099511627776 - (1350137433855 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G019082E0LogUp - q11EdgeS004G019082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1350137433855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1350137433855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1350137433855 : Int) = (1 : Int) * 1099511627776 * (1350137433855 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G019082E0LogUp - q11EdgeS004G019082E0LogDown) / q11EdgeS004G019082E0LogDown) = N3.frac (1) (1350137433855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (56591393411496623249973280529558812050997958797398838614237984928203472032100832649726653202923104452948777303509995435523876493426533468342511274721241999605760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1232898425411032463303142309485676265150924885103992377490306296254847894739392664642372928342221896919026912196175583702641118832599302264 : Int) * 56591393411496623249973280529558812050997958797398838614237984928203472032100832649726653202923104452948777303509995435523876493426533468342511274721241999605760 - (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839 : Int) * 6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765) * (169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280 : Int) = (34861478326607473899416949870882296706640869335443600393801540866503805630643913594888997968450315550354892476110886638950282577465148578591072134685460023998211 : Int) * 6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 * 56591393411496623249973280529558812050997958797398838614237984928203472032100832649726653202923104452948777303509995435523876493426533468342511274721241999605760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))))) = N3.frac (34861478326607473899416949870882296706640869335443600393801540866503805630643913594888997968450315550354892476110886638950282577465148578591072134685460023998211) (169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G019082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((34861478326607473899416949870882296706640869335443600393801540866503805630643913594888997968450315550354892476110886638950282577465148578591072134685460023998211 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280) * (16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 : Int) = (25770041184371258695192656343641249487788627725873258672034836091360078439329732648605268627804010586728287637801581670591559538628248026156667462994135569753222902859830708627 : Int) * 169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))))) + ((q11EdgeS004G019082E0LogK : Rat) * L2.lo)) = N3.frac (25770041184371258695192656343641249487788627725873258672034836091360078439329732648605268627804010586728287637801581670591559538628248026156667462994135569753222902859830708627) (16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (56591393411496623249973280529558812050997958797398838614237984928203472032100832649726653202923104452948777303509995435523876493426533468342511274721241999605760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33954836046897973949983968317735287230598775278439303168542790956922083219260499589835991921753862671769266382105997261314325896055920081005506764832745199763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1232898425411032463303142309485676265150924885103992377490306296254847894739392664642372928342221896919026912196175583702641118832599302264 : Int) * 56591393411496623249973280529558812050997958797398838614237984928203472032100832649726653202923104452948777303509995435523876493426533468342511274721241999605760 + (15393423865226227368185163166361870030147203186662911699912581867044475966928842313432614079683665694777132926847107700984510004926638765790412931839 : Int) * 6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765) * (33954836046897973949983968317735287230598775278439303168542790956922083219260499589835991921753862671769266382105997261314325896055920081005506764832745199763456 : Int) = (6972295665339966888521661447018281537127808111124896722584303667340656224369236090138114204466182246966598894055909887302273044734211127724126393456040500317849 : Int) * 6004172213388847048443025239854922830704389759030303368227954869018686817812450563076011696527501044369020798150367131225537394552433165765 * 56591393411496623249973280529558812050997958797398838614237984928203472032100832649726653202923104452948777303509995435523876493426533468342511274721241999605760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))))) = N3.frac (6972295665339966888521661447018281537127808111124896722584303667340656224369236090138114204466182246966598894055909887302273044734211127724126393456040500317849) (33954836046897973949983968317735287230598775278439303168542790956922083219260499589835991921753862671769266382105997261314325896055920081005506764832745199763456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (33954836046897973949983968317735287230598775278439303168542790956922083219260499589835991921753862671769266382105997261314325896055920081005506764832745199763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1350137433855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6972295665339966888521661447018281537127808111124896722584303667340656224369236090138114204466182246966598894055909887302273044734211127724126393456040500317849 : Int) * 1350137433855 + (1 : Int) * 33954836046897973949983968317735287230598775278439303168542790956922083219260499589835991921753862671769266382105997261314325896055920081005506764832745199763456) * (169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280 : Int) = (34861478326825580293347175807271931186741264156227810265428568874831117582392127140496569518904001394491412908375620332827584440708499410400912038614902006089981 : Int) * 33954836046897973949983968317735287230598775278439303168542790956922083219260499589835991921753862671769266382105997261314325896055920081005506764832745199763456 * 1350137433855 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))))) + ((q11EdgeS004G019082E0LogUp - q11EdgeS004G019082E0LogDown) / q11EdgeS004G019082E0LogDown)) = N3.frac (34861478326825580293347175807271931186741264156227810265428568874831117582392127140496569518904001394491412908375620332827584440708499410400912038614902006089981) (169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G019082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((34861478326825580293347175807271931186741264156227810265428568874831117582392127140496569518904001394491412908375620332827584440708499410400912038614902006089981 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280) * (16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 : Int) = (25770041184392058941838562248111561055057021671945032462769414773411899669591882598172757525379988945954026196712168249017443263514609225003768976178683106879938092569334593133 : Int) * 169774180234489869749919841588676436152993876392196515842713954784610416096302497949179959608769313358846331910529986306571629480279600405027533824163725998817280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))))) + ((q11EdgeS004G019082E0LogUp - q11EdgeS004G019082E0LogDown) / q11EdgeS004G019082E0LogDown)) + ((q11EdgeS004G019082E0LogK : Rat) * L2.hi)) = N3.frac (25770041184392058941838562248111561055057021671945032462769414773411899669591882598172757525379988945954026196712168249017443263514609225003768976178683106879938092569334593133) (16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1750020799100 : Int) * 16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 ≤ (25770041184371258695192656343641249487788627725873258672034836091360078439329732648605268627804010586728287637801581670591559538628248026156667462994135569753222902859830708627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14100751213825119172367481866985368927133177041226811166706287979175036948142168962454103615357289819624181577179391240634392851435712688138399359702619745576388006264336023552 rfl
  have hInt114 : (25770041184371258695192656343641249487788627725873258672034836091360078439329732648605268627804010586728287637801581670591559538628248026156667462994135569753222902859830708627 : Int) * 1099511627776 < ((1750020799100 : Int)+1) * 16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090176314030741513927058689796059996759213819540221060115034918222044054694296677535745437908216291410815591412106782071794347229868099999755034844244382423611993735663976447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))))) + ((q11EdgeS004G019082E0LogK : Rat) * L2.lo))) = N3.frac (1750020799100) 1099511627776 := root129_rdn_cert (1750020799100 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1750020799103 : Int)-1) * 16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 < (25770041184392058941838562248111561055057021671945032462769414773411899669591882598172757525379988945954026196712168249017443263514609225003768976178683106879938092569334593133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4589009205895683110060227146576060601948356897923340185410358655272277192815262625046111896867747541141705324018093316331180819967950412916678606855303703017648636851501662207 rfl
  have hInt118 : (25770041184392058941838562248111561055057021671945032462769414773411899669591882598172757525379988945954026196712168249017443263514609225003768976178683106879938092569334593133 : Int) * 1099511627776 ≤ (1750020799103 : Int) * 16190927527855860686294540556781428923892390860767032226821322897397081002836465639989849053265506111034997168591498022706187198665580788138154394546864128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11601918321960177576234313410205368321944033962843692041410964242124803810021203014943737156397758569893291844573404706375006378697630375221475787691560424982351363148498337792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))))) + ((q11EdgeS004G019082E0LogUp - q11EdgeS004G019082E0LogDown) / q11EdgeS004G019082E0LogDown)) + ((q11EdgeS004G019082E0LogK : Rat) * L2.hi))) = N3.frac (1750020799103) 1099511627776 := root129_rup_cert (1750020799103 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G019082E0LogPositive.lo = N3.frac (437505199775) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G019082E0LogPositive.hi = N3.frac (1750020799103) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1750020799100 : Int) * 274877906944 = (437505199775 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))))) + ((q11EdgeS004G019082E0LogK : Rat) * L2.lo))) = q11EdgeS004G019082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1750020799103 : Int) * 1099511627776 = (1750020799103 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E0LogY * q11EdgeS004G019082E0LogP6) / ((1 : Rat) - (q11EdgeS004G019082E0LogY ^ 2))))) + ((q11EdgeS004G019082E0LogUp - q11EdgeS004G019082E0LogDown) / q11EdgeS004G019082E0LogDown)) + ((q11EdgeS004G019082E0LogK : Rat) * L2.hi))) = q11EdgeS004G019082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G019082E0LogValue : QI := ⟨((437505199775 : Rat) / 274877906944), ((1750020799103 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082E0LogValue_exact : logI q11EdgeS004G019082E0LogArgument = q11EdgeS004G019082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082E0LogArgument q11EdgeS004G019082E0LogK q11EdgeS004G019082E0LogPositive q11EdgeS004G019082E0LogValue q11EdgeS004G019082E0LogK_exact q11EdgeS004G019082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E0LogArgument = N3.frac (258070581631495221799484774737669951106801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (258070581631495221799484774737669951106801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258070581631495221799484774737669951106800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082E0LogPositive.lo = N3.frac (437505199775) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G019082E0LogPositive.hi = N3.frac (1750020799103) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G019082E0LogValue.lo = N3.frac (437505199775) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G019082E0LogValue.hi = N3.frac (1750020799103) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (437505199775 : Int) * 274877906944 = (437505199775 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G019082E0LogPositive.lo = q11EdgeS004G019082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1750020799103 : Int) * 1099511627776 = (1750020799103 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G019082E0LogPositive.hi = q11EdgeS004G019082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082E0AtanMagnitude : Rat := ((476891340679392757849 : Rat) / 175057792790000000000)
def q11EdgeS004G019082E0AtanReduced : Rat := ((175057792790000000000 : Rat) / 476891340679392757849)
def q11EdgeS004G019082E0AtanRatio : Rat := ((223339830480607242151 : Rat) / 2082623155507571031396)
def q11EdgeS004G019082E0AtanDown : Rat := ((117911269693 : Rat) / 1099511627776)
def q11EdgeS004G019082E0AtanUp : Rat := ((58955634847 : Rat) / 549755813888)
def q11EdgeS004G019082E0AtanIndex : Nat := 1
theorem q11EdgeS004G019082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082E0AtanArgument = q11EdgeS004G019082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082E0AtanArgument = N3.frac (476891340679392757849) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (476891340679392757849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476891340679392757849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082E0AtanMagnitude = N3.frac (476891340679392757849) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (476891340679392757849 : Int) * 175057792790000000000 = (476891340679392757849 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082E0AtanArgument = q11EdgeS004G019082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082E0AtanMagnitude = q11EdgeS004G019082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G019082E0AtanMagnitude = N3.frac (476891340679392757849) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (476891340679392757849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301833547889392757848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (476891340679392757849 : Int) = (175057792790000000000 : Int) * 1 * (476891340679392757849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082E0AtanMagnitude) = N3.frac (175057792790000000000) (476891340679392757849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082E0AtanReduced = N3.frac (175057792790000000000) (476891340679392757849) := rfl
  have hInt14 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 476891340679392757849 = (175057792790000000000 : Int) * 476891340679392757849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082E0AtanMagnitude) = q11EdgeS004G019082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082E0AtanIndex_exact : atIdx q11EdgeS004G019082E0AtanReduced = q11EdgeS004G019082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G019082E0AtanReduced = N3.frac (175057792790000000000) (476891340679392757849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (476891340679392757849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476891340679392757848 rfl
  have hInt12 : (1 : Int) * 476891340679392757849 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923571001640607242151 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (476891340679392757849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476891340679392757848 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (175057792790000000000 : Int) * 8 < (3 : Int) * 476891340679392757849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30211679718178273546 rfl
  have hBridge25 : q11EdgeS004G019082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G019082E0AtanIndex]
theorem q11EdgeS004G019082E0AtanRatio_exact : (q11EdgeS004G019082E0AtanReduced - (q11EdgeS004G019082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082E0AtanReduced * ((q11EdgeS004G019082E0AtanIndex : Rat) / 4)) = q11EdgeS004G019082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G019082E0AtanReduced = N3.frac (175057792790000000000) (476891340679392757849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G019082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G019082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G019082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1907565362717571031396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 4 - (1 : Int) * 476891340679392757849) * (1907565362717571031396 : Int) = (223339830480607242151 : Int) * 476891340679392757849 * 4 := rfl
  have hBridge16 : (q11EdgeS004G019082E0AtanReduced - ((q11EdgeS004G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (223339830480607242151) (1907565362717571031396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (1 : Int) * (476891340679392757849 : Int) = (43764448197500000000 : Int) * 476891340679392757849 * 4 := rfl
  have hBridge22 : (q11EdgeS004G019082E0AtanReduced * ((q11EdgeS004G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (43764448197500000000) (476891340679392757849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 476891340679392757849 + (43764448197500000000 : Int) * 1) * (476891340679392757849 : Int) = (520655788876892757849 : Int) * 1 * 476891340679392757849 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082E0AtanReduced * ((q11EdgeS004G019082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (520655788876892757849) (476891340679392757849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1907565362717571031396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (476891340679392757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2082623155507571031396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (520655788876892757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223339830480607242151 : Int) * 476891340679392757849 * (2082623155507571031396 : Int) = (223339830480607242151 : Int) * 1907565362717571031396 * (520655788876892757849 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082E0AtanReduced - ((q11EdgeS004G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082E0AtanReduced * ((q11EdgeS004G019082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223339830480607242151) (2082623155507571031396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082E0AtanRatio = N3.frac (223339830480607242151) (2082623155507571031396) := rfl
  have hInt35 : (2082623155507571031396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2082623155507571031396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223339830480607242151 : Int) * 2082623155507571031396 = (223339830480607242151 : Int) * 2082623155507571031396 := rfl
  have hBridge38 : ((q11EdgeS004G019082E0AtanReduced - ((q11EdgeS004G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082E0AtanReduced * ((q11EdgeS004G019082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082E0AtanDown_exact : rdn q11EdgeS004G019082E0AtanRatio = q11EdgeS004G019082E0AtanDown := by
  have hBridge1 : q11EdgeS004G019082E0AtanRatio = N3.frac (223339830480607242151) (2082623155507571031396) := rfl
  have hInt2 : 0 < (2082623155507571031396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117911269693 : Int) * 2082623155507571031396 ≤ (223339830480607242151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1008483032092283304748 rfl
  have hInt4 : (223339830480607242151 : Int) * 1099511627776 < ((117911269693 : Int)+1) * 2082623155507571031396 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074140123415287726647 rfl
  have hBridge5 : (rdn q11EdgeS004G019082E0AtanRatio) = N3.frac (117911269693) 1099511627776 := root129_rdn_cert (117911269693 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117911269693 : Int) * 1099511627776 = (117911269693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082E0AtanRatio) = q11EdgeS004G019082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082E0AtanUp_exact : rup q11EdgeS004G019082E0AtanRatio = q11EdgeS004G019082E0AtanUp := by
  have hBridge1 : q11EdgeS004G019082E0AtanRatio = N3.frac (223339830480607242151) (2082623155507571031396) := rfl
  have hInt2 : 0 < (2082623155507571031396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117911269694 : Int)-1) * 2082623155507571031396 < (223339830480607242151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008483032092283304747 rfl
  have hInt4 : (223339830480607242151 : Int) * 1099511627776 ≤ (117911269694 : Int) * 2082623155507571031396 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1074140123415287726648 rfl
  have hBridge5 : (rup q11EdgeS004G019082E0AtanRatio) = N3.frac (117911269694) 1099511627776 := root129_rup_cert (117911269694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082E0AtanUp = N3.frac (58955634847) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117911269694 : Int) * 549755813888 = (58955634847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082E0AtanRatio) = q11EdgeS004G019082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082E0AtanH0 : Rat := ((1273347257794451218165634703529896176472005991806542938603670266156196832718543243975127671327050042620886591045175959964619 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G019082E0AtanH1 : Rat := ((350025765993916049698700133703226849548758113859900986480379327108627841074047866031469905509116749 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G019082E0AtanH2 : Rat := ((173493722119774994463966466893691777236229233834242539178707916186667322459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G019082E0AtanH3 : Rat := ((143406640846898958812092555458515225455008520256239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G019082E0AtanH4 : Rat := ((13173056408075382498939695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G019082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082E0AtanP1 : Rat := ((13903067520615380314249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G019082E0AtanP2 : Rat := ((193295286482790298519344023116125197992434001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G019082E0AtanP3 : Rat := ((2687397419386926952454025955325131872812719409606558899459772380249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G019082E0AtanP4 : Rat := ((37363067776463973893730431305641378354732472353433382183854052891434043736171640340868001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G019082E0AtanP5 : Rat := ((519461254073507392281638577061805005119471973444750391757268490497645764652910330882865747391592675932808446249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G019082E0AtanP6 : Rat := ((7222104889727514547882682603534897463914899280695593402955133953276201210023748815816815552911693347070831364402276213341831045302001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G019082E0AtanH6_exact : hsum (-q11EdgeS004G019082E0AtanDown ^ 2) 6 0 = q11EdgeS004G019082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge8 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (-13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082E0AtanH5_exact : hsum (-q11EdgeS004G019082E0AtanDown ^ 2) 5 1 = q11EdgeS004G019082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge8 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (-13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13903067520615380314249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH6)) = q11EdgeS004G019082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E0AtanDown ^ 2) 5 0 q11EdgeS004G019082E0AtanH6 q11EdgeS004G019082E0AtanH5 q11EdgeS004G019082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_49af870176fb07fb : q11EdgeS004G019082E0AtanH4 = N3.frac (13173056408075382498939695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanH4_exact : hsum (-q11EdgeS004G019082E0AtanDown ^ 2) 4 2 = q11EdgeS004G019082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge8 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (-13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E0AtanH4 = N3.frac (13173056408075382498939695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49af870176fb07fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13903067520615380314249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13903067520615380314249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH5) = N3.frac (-13903067520615380314249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13903067520615380314249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13173056408075382498939695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH5)) = N3.frac (13173056408075382498939695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13173056408075382498939695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13173056408075382498939695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH5)) = q11EdgeS004G019082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E0AtanDown ^ 2) 4 1 q11EdgeS004G019082E0AtanH5 q11EdgeS004G019082E0AtanH4 q11EdgeS004G019082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0568c68ef1f246b8 : q11EdgeS004G019082E0AtanH3 = N3.frac (143406640846898958812092555458515225455008520256239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanH3_exact : hsum (-q11EdgeS004G019082E0AtanDown ^ 2) 3 3 = q11EdgeS004G019082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge8 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (-13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E0AtanH3 = N3.frac (143406640846898958812092555458515225455008520256239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0568c68ef1f246b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E0AtanH4 = N3.frac (13173056408075382498939695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49af870176fb07fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13903067520615380314249 : Int) * (13173056408075382498939695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-183145892694347155724606140056684784418400214055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH4) = N3.frac (-183145892694347155724606140056684784418400214055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-183145892694347155724606140056684784418400214055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143406640846898958812092555458515225455008520256239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH4)) = N3.frac (143406640846898958812092555458515225455008520256239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143406640846898958812092555458515225455008520256239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143406640846898958812092555458515225455008520256239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH4)) = q11EdgeS004G019082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E0AtanDown ^ 2) 3 2 q11EdgeS004G019082E0AtanH4 q11EdgeS004G019082E0AtanH3 q11EdgeS004G019082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2ce493a81150ed0f : q11EdgeS004G019082E0AtanH2 = N3.frac (173493722119774994463966466893691777236229233834242539178707916186667322459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanH2_exact : hsum (-q11EdgeS004G019082E0AtanDown ^ 2) 2 4 = q11EdgeS004G019082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge8 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (-13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E0AtanH2 = N3.frac (173493722119774994463966466893691777236229233834242539178707916186667322459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ce493a81150ed0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E0AtanH3 = N3.frac (143406640846898958812092555458515225455008520256239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0568c68ef1f246b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13903067520615380314249 : Int) * (143406640846898958812092555458515225455008520256239 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-284827458657010832955997135971431166138334391288747535066219548260407073 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH3) = N3.frac (-284827458657010832955997135971431166138334391288747535066219548260407073) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-284827458657010832955997135971431166138334391288747535066219548260407073 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173493722119774994463966466893691777236229233834242539178707916186667322459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH3)) = N3.frac (173493722119774994463966466893691777236229233834242539178707916186667322459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173493722119774994463966466893691777236229233834242539178707916186667322459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173493722119774994463966466893691777236229233834242539178707916186667322459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH3)) = q11EdgeS004G019082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E0AtanDown ^ 2) 2 3 q11EdgeS004G019082E0AtanH3 q11EdgeS004G019082E0AtanH2 q11EdgeS004G019082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_363651f0af36e5e7 : q11EdgeS004G019082E0AtanH1 = N3.frac (350025765993916049698700133703226849548758113859900986480379327108627841074047866031469905509116749) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanH1_exact : hsum (-q11EdgeS004G019082E0AtanDown ^ 2) 1 5 = q11EdgeS004G019082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge8 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (-13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E0AtanH1 = N3.frac (350025765993916049698700133703226849548758113859900986480379327108627841074047866031469905509116749) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_363651f0af36e5e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E0AtanH2 = N3.frac (173493722119774994463966466893691777236229233834242539178707916186667322459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ce493a81150ed0f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-13903067520615380314249 : Int) * (173493722119774994463966466893691777236229233834242539178707916186667322459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2412094933034113896478447814749249360688132328946720560882538182038413679757824722318838835418291 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH2) = N3.frac (-2412094933034113896478447814749249360688132328946720560882538182038413679757824722318838835418291) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2412094933034113896478447814749249360688132328946720560882538182038413679757824722318838835418291 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350025765993916049698700133703226849548758113859900986480379327108627841074047866031469905509116749 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH2)) = N3.frac (350025765993916049698700133703226849548758113859900986480379327108627841074047866031469905509116749) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350025765993916049698700133703226849548758113859900986480379327108627841074047866031469905509116749 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350025765993916049698700133703226849548758113859900986480379327108627841074047866031469905509116749 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH2)) = q11EdgeS004G019082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E0AtanDown ^ 2) 1 4 q11EdgeS004G019082E0AtanH2 q11EdgeS004G019082E0AtanH1 q11EdgeS004G019082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c9d0b22b6e7c6505 : q11EdgeS004G019082E0AtanH0 = N3.frac (1273347257794451218165634703529896176472005991806542938603670266156196832718543243975127671327050042620886591045175959964619) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanH0_exact : hsum (-q11EdgeS004G019082E0AtanDown ^ 2) 0 6 = q11EdgeS004G019082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge8 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (-13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E0AtanH0 = N3.frac (1273347257794451218165634703529896176472005991806542938603670266156196832718543243975127671327050042620886591045175959964619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9d0b22b6e7c6505
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E0AtanH1 = N3.frac (350025765993916049698700133703226849548758113859900986480379327108627841074047866031469905509116749) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_363651f0af36e5e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-13903067520615380314249 : Int) * (350025765993916049698700133703226849548758113859900986480379327108627841074047866031469905509116749 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4866431858568533714045286611594701321198375643922700247506115331423740179793147366546778546618183939885479081334049256501 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH1) = N3.frac (-4866431858568533714045286611594701321198375643922700247506115331423740179793147366546778546618183939885479081334049256501) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4866431858568533714045286611594701321198375643922700247506115331423740179793147366546778546618183939885479081334049256501 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273347257794451218165634703529896176472005991806542938603670266156196832718543243975127671327050042620886591045175959964619 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH1)) = N3.frac (1273347257794451218165634703529896176472005991806542938603670266156196832718543243975127671327050042620886591045175959964619) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1273347257794451218165634703529896176472005991806542938603670266156196832718543243975127671327050042620886591045175959964619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273347257794451218165634703529896176472005991806542938603670266156196832718543243975127671327050042620886591045175959964619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082E0AtanDown ^ 2)) * q11EdgeS004G019082E0AtanH1)) = q11EdgeS004G019082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E0AtanDown ^ 2) 0 5 q11EdgeS004G019082E0AtanH1 q11EdgeS004G019082E0AtanH0 q11EdgeS004G019082E0AtanH1_exact hBridge33
theorem q11EdgeS004G019082E0AtanP0_exact : (q11EdgeS004G019082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_50ffc993097b2c03 : q11EdgeS004G019082E0AtanP1 = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanP1_exact : (q11EdgeS004G019082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G019082E0AtanP1 = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50ffc993097b2c03
  have hBridge2 : q11EdgeS004G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge10 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13903067520615380314249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E0AtanP0 * (q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13903067520615380314249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13903067520615380314249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E0AtanP0 * (q11EdgeS004G019082E0AtanDown ^ 2)) = q11EdgeS004G019082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0AtanDown ^ 2) 0 q11EdgeS004G019082E0AtanP0 q11EdgeS004G019082E0AtanP1 q11EdgeS004G019082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d200c6a6a80e1478 : q11EdgeS004G019082E0AtanP2 = N3.frac (193295286482790298519344023116125197992434001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanP2_exact : (q11EdgeS004G019082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G019082E0AtanP2 = N3.frac (193295286482790298519344023116125197992434001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d200c6a6a80e1478
  have hBridge2 : q11EdgeS004G019082E0AtanP1 = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50ffc993097b2c03
  have hBridge3 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge10 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13903067520615380314249 : Int) * (13903067520615380314249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (193295286482790298519344023116125197992434001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E0AtanP1 * (q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (193295286482790298519344023116125197992434001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193295286482790298519344023116125197992434001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (193295286482790298519344023116125197992434001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E0AtanP1 * (q11EdgeS004G019082E0AtanDown ^ 2)) = q11EdgeS004G019082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0AtanDown ^ 2) 1 q11EdgeS004G019082E0AtanP1 q11EdgeS004G019082E0AtanP2 q11EdgeS004G019082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c0c7cc5881611498 : q11EdgeS004G019082E0AtanP3 = N3.frac (2687397419386926952454025955325131872812719409606558899459772380249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanP3_exact : (q11EdgeS004G019082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G019082E0AtanP3 = N3.frac (2687397419386926952454025955325131872812719409606558899459772380249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0c7cc5881611498
  have hBridge2 : q11EdgeS004G019082E0AtanP2 = N3.frac (193295286482790298519344023116125197992434001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d200c6a6a80e1478
  have hBridge3 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge10 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193295286482790298519344023116125197992434001 : Int) * (13903067520615380314249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2687397419386926952454025955325131872812719409606558899459772380249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E0AtanP2 * (q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (2687397419386926952454025955325131872812719409606558899459772380249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2687397419386926952454025955325131872812719409606558899459772380249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2687397419386926952454025955325131872812719409606558899459772380249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E0AtanP2 * (q11EdgeS004G019082E0AtanDown ^ 2)) = q11EdgeS004G019082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0AtanDown ^ 2) 2 q11EdgeS004G019082E0AtanP2 q11EdgeS004G019082E0AtanP3 q11EdgeS004G019082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e6df0ef9e80adac1 : q11EdgeS004G019082E0AtanP4 = N3.frac (37363067776463973893730431305641378354732472353433382183854052891434043736171640340868001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanP4_exact : (q11EdgeS004G019082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G019082E0AtanP4 = N3.frac (37363067776463973893730431305641378354732472353433382183854052891434043736171640340868001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6df0ef9e80adac1
  have hBridge2 : q11EdgeS004G019082E0AtanP3 = N3.frac (2687397419386926952454025955325131872812719409606558899459772380249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0c7cc5881611498
  have hBridge3 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge10 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2687397419386926952454025955325131872812719409606558899459772380249 : Int) * (13903067520615380314249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37363067776463973893730431305641378354732472353433382183854052891434043736171640340868001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E0AtanP3 * (q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (37363067776463973893730431305641378354732472353433382183854052891434043736171640340868001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37363067776463973893730431305641378354732472353433382183854052891434043736171640340868001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37363067776463973893730431305641378354732472353433382183854052891434043736171640340868001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E0AtanP3 * (q11EdgeS004G019082E0AtanDown ^ 2)) = q11EdgeS004G019082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0AtanDown ^ 2) 3 q11EdgeS004G019082E0AtanP3 q11EdgeS004G019082E0AtanP4 q11EdgeS004G019082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d589b17a11d73d08 : q11EdgeS004G019082E0AtanP5 = N3.frac (519461254073507392281638577061805005119471973444750391757268490497645764652910330882865747391592675932808446249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanP5_exact : (q11EdgeS004G019082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G019082E0AtanP5 = N3.frac (519461254073507392281638577061805005119471973444750391757268490497645764652910330882865747391592675932808446249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d589b17a11d73d08
  have hBridge2 : q11EdgeS004G019082E0AtanP4 = N3.frac (37363067776463973893730431305641378354732472353433382183854052891434043736171640340868001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6df0ef9e80adac1
  have hBridge3 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge10 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37363067776463973893730431305641378354732472353433382183854052891434043736171640340868001 : Int) * (13903067520615380314249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (519461254073507392281638577061805005119471973444750391757268490497645764652910330882865747391592675932808446249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E0AtanP4 * (q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (519461254073507392281638577061805005119471973444750391757268490497645764652910330882865747391592675932808446249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (519461254073507392281638577061805005119471973444750391757268490497645764652910330882865747391592675932808446249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (519461254073507392281638577061805005119471973444750391757268490497645764652910330882865747391592675932808446249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E0AtanP4 * (q11EdgeS004G019082E0AtanDown ^ 2)) = q11EdgeS004G019082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0AtanDown ^ 2) 4 q11EdgeS004G019082E0AtanP4 q11EdgeS004G019082E0AtanP5 q11EdgeS004G019082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4bc316189da86988 : q11EdgeS004G019082E0AtanP6 = N3.frac (7222104889727514547882682603534897463914899280695593402955133953276201210023748815816815552911693347070831364402276213341831045302001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanP6_exact : (q11EdgeS004G019082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G019082E0AtanP6 = N3.frac (7222104889727514547882682603534897463914899280695593402955133953276201210023748815816815552911693347070831364402276213341831045302001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4bc316189da86988
  have hBridge2 : q11EdgeS004G019082E0AtanP5 = N3.frac (519461254073507392281638577061805005119471973444750391757268490497645764652910330882865747391592675932808446249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d589b17a11d73d08
  have hBridge3 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117911269693 : Int) * (117911269693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13903067520615380314249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E0AtanDown ^ 2) = (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanDown) := pow_two q11EdgeS004G019082E0AtanDown
  have hBridge10 : (q11EdgeS004G019082E0AtanDown ^ 2) = N3.frac (13903067520615380314249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (519461254073507392281638577061805005119471973444750391757268490497645764652910330882865747391592675932808446249 : Int) * (13903067520615380314249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7222104889727514547882682603534897463914899280695593402955133953276201210023748815816815552911693347070831364402276213341831045302001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E0AtanP5 * (q11EdgeS004G019082E0AtanDown ^ 2)) = N3.frac (7222104889727514547882682603534897463914899280695593402955133953276201210023748815816815552911693347070831364402276213341831045302001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7222104889727514547882682603534897463914899280695593402955133953276201210023748815816815552911693347070831364402276213341831045302001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7222104889727514547882682603534897463914899280695593402955133953276201210023748815816815552911693347070831364402276213341831045302001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E0AtanP5 * (q11EdgeS004G019082E0AtanDown ^ 2)) = q11EdgeS004G019082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E0AtanDown ^ 2) 5 q11EdgeS004G019082E0AtanP5 q11EdgeS004G019082E0AtanP6 q11EdgeS004G019082E0AtanP5_exact hBridge19
def q11EdgeS004G019082E0AtanSeries : QI := ⟨((2359636898429955894211980298996317802593831437831260109608193955285984777835788972493299112653466300729527075631509547108410794121257439901047035542959884678461 : Rat) / (6435 * 2 ^ 520)), ((2359636898450887398015093466048464976958634288471857062366683204165912242149494494140180011168681569766257015975726218232272988090420730795272489556043982097091 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G019082E0AtanShifted : QI := ⟨((741062145809500925870669875197679458694933537306980539351880932530818394150357302474585061316546966045712303412149233773069912893177250884566450689809215820978801478033616557 : Rat) / (613689422607421875 * 2 ^ 520)), ((741062145811497109632961606077948284977502600711319921343421656811781303336068103981270305771920652429163632799038990088791529231236434979538520812133422556738909841380987219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G019082E0AtanPositive : QI := ⟨((2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G019082E0AtanValue : QI := ⟨((670144790573 : Rat) / 549755813888), ((335072395287 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1b0a74104feb6084 : q11EdgeS004G019082E0AtanSeries.lo = N3.frac (2359636898429955894211980298996317802593831437831260109608193955285984777835788972493299112653466300729527075631509547108410794121257439901047035542959884678461) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2776a5a35d89d82f : q11EdgeS004G019082E0AtanSeries.hi = N3.frac (2359636898450887398015093466048464976958634288471857062366683204165912242149494494140180011168681569766257015975726218232272988090420730795272489556043982097091) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanSeries_exact : atser q11EdgeS004G019082E0AtanRatio = q11EdgeS004G019082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082E0AtanRatio q11EdgeS004G019082E0AtanDown q11EdgeS004G019082E0AtanUp q11EdgeS004G019082E0AtanH0 q11EdgeS004G019082E0AtanP6 q11EdgeS004G019082E0AtanSeries
    q11EdgeS004G019082E0AtanDown_exact q11EdgeS004G019082E0AtanUp_exact q11EdgeS004G019082E0AtanH0_exact q11EdgeS004G019082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E0AtanDown = N3.frac (117911269693) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082E0AtanUp = N3.frac (58955634847) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082E0AtanH0 = N3.frac (1273347257794451218165634703529896176472005991806542938603670266156196832718543243975127671327050042620886591045175959964619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9d0b22b6e7c6505
  have hBridge7 : q11EdgeS004G019082E0AtanP6 = N3.frac (7222104889727514547882682603534897463914899280695593402955133953276201210023748815816815552911693347070831364402276213341831045302001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4bc316189da86988
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (117911269693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117911269693 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G019082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (117911269693 : Int) * (1273347257794451218165634703529896176472005991806542938603670266156196832718543243975127671327050042620886591045175959964619 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (150141991926643533944060534272433687152280219764613232715682105592388415205868558802434376237950860781578503391495141362028361646991967 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanH0) = N3.frac (150141991926643533944060534272433687152280219764613232715682105592388415205868558802434376237950860781578503391495141362028361646991967) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (117911269693 : Int) * (7222104889727514547882682603534897463914899280695593402955133953276201210023748815816815552911693347070831364402276213341831045302001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (851567557403794993137975950589722690004771424687029822372514422743691421793643181556665922743807585659782648581759950334427445181044340543555693 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanP6) = N3.frac (851567557403794993137975950589722690004771424687029822372514422743691421793643181556665922743807585659782648581759950334427445181044340543555693) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (851567557403794993137975950589722690004771424687029822372514422743691421793643181556665922743807585659782648581759950334427445181044340543555693 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (851567557403794993137975950589722690004771424687029822372514422743691421793643181556665922743807585659782648581759950334427445181044340543555693 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanP6) / (13 : Rat)) = N3.frac (851567557403794993137975950589722690004771424687029822372514422743691421793643181556665922743807585659782648581759950334427445181044340543555693) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((150141991926643533944060534272433687152280219764613232715682105592388415205868558802434376237950860781578503391495141362028361646991967 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (851567557403794993137975950589722690004771424687029822372514422743691421793643181556665922743807585659782648581759950334427445181044340543555693 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2359636898429955894211980298996317802593831437831260109608193955285984777835788972493299112653466300729527075631509547108410794121257439901047035542959884678461 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanH0) - ((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanP6) / (13 : Rat))) = N3.frac (2359636898429955894211980298996317802593831437831260109608193955285984777835788972493299112653466300729527075631509547108410794121257439901047035542959884678461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((150141991926643533944060534272433687152280219764613232715682105592388415205868558802434376237950860781578503391495141362028361646991967 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (851567557403794993137975950589722690004771424687029822372514422743691421793643181556665922743807585659782648581759950334427445181044340543555693 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2359636898430798946093810056039524398784915263294364833318634114810133567114305227000874819403207399993043445141312731930506736472088523071776269440098004814531 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanH0) + ((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanP6) / (13 : Rat))) = N3.frac (2359636898430798946093810056039524398784915263294364833318634114810133567114305227000874819403207399993043445141312731930506736472088523071776269440098004814531) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58955634847 : Int) * 1099511627776 - (117911269693 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G019082E0AtanUp - q11EdgeS004G019082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2359636898430798946093810056039524398784915263294364833318634114810133567114305227000874819403207399993043445141312731930506736472088523071776269440098004814531 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2359636898450887398015093466048464976958634288471857062366683204165912242149494494140180011168681569766257015975726218232272988090420730795272489556043982097091 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanH0) + ((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G019082E0AtanUp - q11EdgeS004G019082E0AtanDown)) = N3.frac (2359636898450887398015093466048464976958634288471857062366683204165912242149494494140180011168681569766257015975726218232272988090420730795272489556043982097091) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G019082E0AtanSeries.lo = N3.frac (2359636898429955894211980298996317802593831437831260109608193955285984777835788972493299112653466300729527075631509547108410794121257439901047035542959884678461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b0a74104feb6084
  have hBridge52 : q11EdgeS004G019082E0AtanSeries.hi = N3.frac (2359636898450887398015093466048464976958634288471857062366683204165912242149494494140180011168681569766257015975726218232272988090420730795272489556043982097091) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2776a5a35d89d82f
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2359636898429955894211980298996317802593831437831260109608193955285984777835788972493299112653466300729527075631509547108410794121257439901047035542959884678461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2359636898429955894211980298996317802593831437831260109608193955285984777835788972493299112653466300729527075631509547108410794121257439901047035542959884678461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanH0) - ((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanP6) / (13 : Rat))) = q11EdgeS004G019082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2359636898450887398015093466048464976958634288471857062366683204165912242149494494140180011168681569766257015975726218232272988090420730795272489556043982097091 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2359636898450887398015093466048464976958634288471857062366683204165912242149494494140180011168681569766257015975726218232272988090420730795272489556043982097091 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanH0) + ((q11EdgeS004G019082E0AtanDown * q11EdgeS004G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G019082E0AtanUp - q11EdgeS004G019082E0AtanDown)) = q11EdgeS004G019082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_01bd256ee00a9372 : q11EdgeS004G019082E0AtanShifted.lo = N3.frac (741062145809500925870669875197679458694933537306980539351880932530818394150357302474585061316546966045712303412149233773069912893177250884566450689809215820978801478033616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_404fa1d8b7240e05 : q11EdgeS004G019082E0AtanShifted.hi = N3.frac (741062145811497109632961606077948284977502600711319921343421656811781303336068103981270305771920652429163632799038990088791529231236434979538520812133422556738909841380987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanShifted_exact : atanS q11EdgeS004G019082E0AtanReduced = q11EdgeS004G019082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082E0AtanReduced q11EdgeS004G019082E0AtanRatio q11EdgeS004G019082E0AtanIndex q11EdgeS004G019082E0AtanSeries q11EdgeS004G019082E0AtanShifted
    q11EdgeS004G019082E0AtanIndex_exact q11EdgeS004G019082E0AtanRatio_exact q11EdgeS004G019082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082E0AtanSeries.lo = N3.frac (2359636898429955894211980298996317802593831437831260109608193955285984777835788972493299112653466300729527075631509547108410794121257439901047035542959884678461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b0a74104feb6084
  have hBridge9 : q11EdgeS004G019082E0AtanSeries.hi = N3.frac (2359636898450887398015093466048464976958634288471857062366683204165912242149494494140180011168681569766257015975726218232272988090420730795272489556043982097091) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2776a5a35d89d82f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2359636898429955894211980298996317802593831437831260109608193955285984777835788972493299112653466300729527075631509547108410794121257439901047035542959884678461 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (741062145809500925870669875197679458694933537306980539351880932530818394150357302474585061316546966045712303412149233773069912893177250884566450689809215820978801478033616557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G019082E0AtanSeries.lo) = N3.frac (741062145809500925870669875197679458694933537306980539351880932530818394150357302474585061316546966045712303412149233773069912893177250884566450689809215820978801478033616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2359636898450887398015093466048464976958634288471857062366683204165912242149494494140180011168681569766257015975726218232272988090420730795272489556043982097091 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (741062145811497109632961606077948284977502600711319921343421656811781303336068103981270305771920652429163632799038990088791529231236434979538520812133422556738909841380987219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G019082E0AtanSeries.hi) = N3.frac (741062145811497109632961606077948284977502600711319921343421656811781303336068103981270305771920652429163632799038990088791529231236434979538520812133422556738909841380987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082E0AtanShifted.lo = N3.frac (741062145809500925870669875197679458694933537306980539351880932530818394150357302474585061316546966045712303412149233773069912893177250884566450689809215820978801478033616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01bd256ee00a9372
  have hBridge21 : q11EdgeS004G019082E0AtanShifted.hi = N3.frac (741062145811497109632961606077948284977502600711319921343421656811781303336068103981270305771920652429163632799038990088791529231236434979538520812133422556738909841380987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_404fa1d8b7240e05
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (741062145809500925870669875197679458694933537306980539351880932530818394150357302474585061316546966045712303412149233773069912893177250884566450689809215820978801478033616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (741062145809500925870669875197679458694933537306980539351880932530818394150357302474585061316546966045712303412149233773069912893177250884566450689809215820978801478033616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G019082E0AtanSeries.lo) = q11EdgeS004G019082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (741062145811497109632961606077948284977502600711319921343421656811781303336068103981270305771920652429163632799038990088791529231236434979538520812133422556738909841380987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (741062145811497109632961606077948284977502600711319921343421656811781303336068103981270305771920652429163632799038990088791529231236434979538520812133422556738909841380987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G019082E0AtanSeries.hi) = q11EdgeS004G019082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e4022751945eac0d : q11EdgeS004G019082E0AtanPositive.lo = N3.frac (2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c731302748baab3 : q11EdgeS004G019082E0AtanPositive.hi = N3.frac (2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E0AtanPositive_exact : atanP q11EdgeS004G019082E0AtanMagnitude = q11EdgeS004G019082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082E0AtanMagnitude q11EdgeS004G019082E0AtanReduced q11EdgeS004G019082E0AtanShifted q11EdgeS004G019082E0AtanPositive
    q11EdgeS004G019082E0AtanReduced_exact q11EdgeS004G019082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E0AtanMagnitude = N3.frac (476891340679392757849) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (476891340679392757849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301833547889392757848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082E0AtanShifted.lo = N3.frac (741062145809500925870669875197679458694933537306980539351880932530818394150357302474585061316546966045712303412149233773069912893177250884566450689809215820978801478033616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01bd256ee00a9372
  have hBridge24 : q11EdgeS004G019082E0AtanShifted.hi = N3.frac (741062145811497109632961606077948284977502600711319921343421656811781303336068103981270305771920652429163632799038990088791529231236434979538520812133422556738909841380987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_404fa1d8b7240e05
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (741062145811497109632961606077948284977502600711319921343421656811781303336068103981270305771920652429163632799038990088791529231236434979538520812133422556738909841380987219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082E0AtanShifted.hi) = N3.frac (2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (741062145809500925870669875197679458694933537306980539351880932530818394150357302474585061316546966045712303412149233773069912893177250884566450689809215820978801478033616557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082E0AtanShifted.lo) = N3.frac (2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082E0AtanPositive.lo = N3.frac (2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4022751945eac0d
  have hBridge46 : q11EdgeS004G019082E0AtanPositive.hi = N3.frac (2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c731302748baab3
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082E0AtanShifted.hi) = q11EdgeS004G019082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082E0AtanShifted.lo) = q11EdgeS004G019082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082E0AtanValue_exact : atanI q11EdgeS004G019082E0AtanArgument = q11EdgeS004G019082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082E0AtanArgument q11EdgeS004G019082E0AtanMagnitude q11EdgeS004G019082E0AtanPositive q11EdgeS004G019082E0AtanValue
    q11EdgeS004G019082E0AtanMagnitude_exact q11EdgeS004G019082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E0AtanArgument = N3.frac (476891340679392757849) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (476891340679392757849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476891340679392757849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082E0AtanPositive.lo = N3.frac (2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4022751945eac0d
  have hBridge10 : q11EdgeS004G019082E0AtanPositive.hi = N3.frac (2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c731302748baab3
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1340289581146 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 477683542475664049786072803275213749646156020275089681072363344807833006088329678615601755338279214128523341515127345919547148793993118290130712033482403210422456737842855936 rfl
  have hInt13 : (2567705422540002451791748197902822923155273515564669586926261532712878290118889274962816258185206112068933056629225737684098358691582435792904875184811569463758935834639871661 : Int) * 1099511627776 < ((1340289581146 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1628743313705503243567414766633346304805253136353622510960134650562029091898078397451782549073440110998072239720957559774884155793284132139686195470281052789577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G019082E0AtanPositive.lo) = N3.frac (1340289581146) 1099511627776 := root129_rdn_cert (1340289581146 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1340289581148 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 566083955692101731935675269137461652823410123837780287904534210500661796205918012405027734954068298083642867141989824125008433143044142140260116372767120516188161206206332927 rfl
  have hInt17 : (2567705422541998635564572063063997585904610016818551769190059302776984760264762566446350813130511838832721307538174090625452952935822044416349101830072162451668128735506059603 : Int) * 1099511627776 ≤ (1340289581148 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1540342900489065561417812300771098401627999032790931904127963784869200301780490063662356569457651027042952714094095081569422871444233108289556791130996335483811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G019082E0AtanPositive.hi) = N3.frac (1340289581148) 1099511627776 := root129_rup_cert (1340289581148 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082E0AtanValue.lo = N3.frac (670144790573) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G019082E0AtanValue.hi = N3.frac (335072395287) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1340289581146 : Int) * 549755813888 = (670144790573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082E0AtanPositive.lo) = q11EdgeS004G019082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1340289581148 : Int) * 274877906944 = (335072395287 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082E0AtanPositive.hi) = q11EdgeS004G019082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082E0 : EV := ⟨⟨((556522678379 : Rat) / 1099511627776), ((34782667399 : Rat) / 68719476736)⟩, ⟨((437505199775 : Rat) / 549755813888), ((1750020799103 : Rat) / 2199023255552)⟩, ⟨((670144790573 : Rat) / 549755813888), ((335072395287 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G019082E0AtU_exact : edge q11EdgeS004G019082E0U q11EdgeS004G019082Y = q11EdgeS004G019082E0 := by
  refine q11Edge082_exact q11EdgeS004G019082E0U q11EdgeS004G019082Y q11EdgeS004G019082E0LogArgument q11EdgeS004G019082E0AtanArgument q11EdgeS004G019082E0LogValue q11EdgeS004G019082E0AtanValue q11EdgeS004G019082E0
    q11EdgeS004G019082E0LogArgument_exact q11EdgeS004G019082E0AtanArgument_exact q11EdgeS004G019082E0LogValue_exact q11EdgeS004G019082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E0U = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge5 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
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
  have hInt17 : 0 < (229218770443457005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229218770443457004999 rfl
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (476891340679392757849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476891340679392757849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082E0LogValue.lo = N3.frac (437505199775) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G019082E0LogValue.hi = N3.frac (1750020799103) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (437505199775 : Int) * (549755813888 : Int) = (437505199775 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.lo) = N3.frac (437505199775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1750020799103 : Int) * (2199023255552 : Int) = (1750020799103 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.hi) = N3.frac (1750020799103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082E0AtanValue.lo = N3.frac (670144790573) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G019082E0AtanValue.hi = N3.frac (335072395287) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((437505199775 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-112250614113 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.lo) - (1 : Rat)) = N3.frac (-112250614113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (476891340679392757849 : Int) * (-112250614113 : Int) * (126014351703549344468109885440000 : Int) = (-53531345856433735712474950922937 : Int) * 229218770443457005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.lo) - (1 : Rat))) = N3.frac (-53531345856433735712474950922937) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (670144790573 : Int) * (196897424536795850731421696 : Int) = (183303231074103405263546875 : Int) * 45843754088691401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082E0AtanValue.lo) = N3.frac (183303231074103405263546875) (196897424536795850731421696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-53531345856433735712474950922937 : Int) * 196897424536795850731421696 + (183303231074103405263546875 : Int) * 126014351703549344468109885440000) * (126014351703549344468109885440000 : Int) = (63782722030992443656195049077063 : Int) * 126014351703549344468109885440000 * 196897424536795850731421696 := rfl
  have hBridge57 : ((q11EdgeS004G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E0AtanValue.lo)) = N3.frac (63782722030992443656195049077063) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1750020799103 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-449002456449 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.hi) - (1 : Rat)) = N3.frac (-449002456449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (476891340679392757849 : Int) * (-449002456449 : Int) * (504057406814197377872439541760000 : Int) = (-214125383424304268827861625418201 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.hi) - (1 : Rat))) = N3.frac (-214125383424304268827861625418201) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (98448712268397925365710848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (335072395287 : Int) * (98448712268397925365710848 : Int) = (91651615537188466532390625 : Int) * 45843754088691401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082E0AtanValue.hi) = N3.frac (91651615537188466532390625) (98448712268397925365710848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (98448712268397925365710848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-214125383424304268827861625418201 : Int) * 98448712268397925365710848 + (91651615537188466532390625 : Int) * 504057406814197377872439541760000) * (504057406814197377872439541760000 : Int) = (255130888126100679817978374581799 : Int) * 504057406814197377872439541760000 * 98448712268397925365710848 := rfl
  have hBridge77 : ((q11EdgeS004G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E0AtanValue.hi)) = N3.frac (255130888126100679817978374581799) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (126014351703549344468109885440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (556522678379 : Int) * 126014351703549344468109885440000 ≤ (63782722030992443656195049077063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28055860996782720518090693541888 rfl
  have hInt80 : (63782722030992443656195049077063 : Int) * 1099511627776 < ((556522678379 : Int)+1) * 126014351703549344468109885440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97958490706766623950019191898111 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E0AtanValue.lo))) = N3.frac (556522678379) 1099511627776 := root129_rdn_cert (556522678379 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (504057406814197377872439541760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((556522678384 : Int)-1) * 504057406814197377872439541760000 < (255130888126100679817978374581799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438948854340002127488103978369023 rfl
  have hInt84 : (255130888126100679817978374581799 : Int) * 1099511627776 ≤ (556522678384 : Int) * 504057406814197377872439541760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65108552474195250384335563390976 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E0AtanValue.hi))) = N3.frac (556522678384) 1099511627776 := root129_rup_cert (556522678384 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082E0.g.lo = N3.frac (556522678379) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (556522678379 : Int) * 1099511627776 = (556522678379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E0AtanValue.lo))) = q11EdgeS004G019082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082E0.g.hi = N3.frac (34782667399) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (556522678384 : Int) * 68719476736 = (34782667399 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E0AtanValue.hi))) = q11EdgeS004G019082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082E0.l.lo = N3.frac (437505199775) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (437505199775 : Int) * 549755813888 = (437505199775 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.lo) = q11EdgeS004G019082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082E0.l.hi = N3.frac (1750020799103) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1750020799103 : Int) * 2199023255552 = (1750020799103 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E0LogValue.hi) = q11EdgeS004G019082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082E0.a.lo = N3.frac (670144790573) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (670144790573 : Int) * 549755813888 = (670144790573 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G019082E0AtanValue.lo = q11EdgeS004G019082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082E0.a.hi = N3.frac (335072395287) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (335072395287 : Int) * 274877906944 = (335072395287 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G019082E0AtanValue.hi = q11EdgeS004G019082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082E0_exact : edge (q11EdgeS004G019082X) q11EdgeS004G019082Y = q11EdgeS004G019082E0 := by
  rw [q11EdgeS004G019082E0U_exact]
  exact q11EdgeS004G019082E0AtU_exact

end Li2Lean.P0.Q11Data
end
