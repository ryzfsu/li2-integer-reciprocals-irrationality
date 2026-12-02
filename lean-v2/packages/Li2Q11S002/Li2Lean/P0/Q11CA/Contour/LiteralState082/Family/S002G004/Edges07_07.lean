/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G004.Coordinates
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
def q11EdgeS002G004082P07U : Rat := ((31900714562351870267 : Rat) / 25105305393387805625)
def q11EdgeS002G004082P07LogArgument : Rat := ((1031461389925273464696529768792798651289 : Rat) / 630276358895266841746646864452781640625)
def q11EdgeS002G004082P07AtanArgument : Rat := ((31900714562351870267 : Rat) / 3715615741250000000)
theorem q11EdgeS002G004082P07U_exact : q11EdgeS002G004082X - pinnedEdge 7 = q11EdgeS002G004082P07U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25105305393387805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 32 - (36 : Int) * 200842443147102445000) * (25105305393387805625 : Int) = (31900714562351870267 : Int) * 200842443147102445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G004082X - pinnedEdge 7) = N3.frac (31900714562351870267) (25105305393387805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082P07U = N3.frac (31900714562351870267) (25105305393387805625) := rfl
  have hInt9 : (25105305393387805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25105305393387805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31900714562351870267 : Int) * 25105305393387805625 = (31900714562351870267 : Int) * 25105305393387805625 := rfl
  have hBridge12 : (q11EdgeS002G004082X - pinnedEdge 7) = q11EdgeS002G004082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082P07LogArgument_exact : q11EdgeS002G004082P07U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082P07LogArgument := by
  have hBridge1 : q11EdgeS002G004082P07U = N3.frac (31900714562351870267) (25105305393387805625) := rfl
  have hInt2 : (25105305393387805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25105305393387805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (630276358895266841746646864452781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31900714562351870267 : Int) * (31900714562351870267 : Int) * (630276358895266841746646864452781640625 : Int) = (1017655589588648677744967268792798651289 : Int) * 25105305393387805625 * 25105305393387805625 := rfl
  have hBridge6 : (q11EdgeS002G004082P07U * q11EdgeS002G004082P07U) = N3.frac (1017655589588648677744967268792798651289) (630276358895266841746646864452781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07U ^ 2) = (q11EdgeS002G004082P07U * q11EdgeS002G004082P07U) := pow_two q11EdgeS002G004082P07U
  have hBridge8 : (q11EdgeS002G004082P07U ^ 2) = N3.frac (1017655589588648677744967268792798651289) (630276358895266841746646864452781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt10 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5944985186000000 : Int) * (5944985186000000 : Int) * (1613507478771883114871415972999121 : Int) = (35342848861759454596000000000000 : Int) * 40168488629420489 * 40168488629420489 := rfl
  have hBridge14 : (q11EdgeS002G004082Y * q11EdgeS002G004082Y) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G004082Y ^ 2) = (q11EdgeS002G004082Y * q11EdgeS002G004082Y) := pow_two q11EdgeS002G004082Y
  have hBridge16 : (q11EdgeS002G004082Y ^ 2) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := hBridge15.trans hBridge14
  have hInt17 : (630276358895266841746646864452781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (630276358895266841746646864452781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1017655589588648677744967268792798651289 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 630276358895266841746646864452781640625) * (630276358895266841746646864452781640625 : Int) = (1031461389925273464696529768792798651289 : Int) * 630276358895266841746646864452781640625 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082P07U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (1031461389925273464696529768792798651289) (630276358895266841746646864452781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082P07LogArgument = N3.frac (1031461389925273464696529768792798651289) (630276358895266841746646864452781640625) := rfl
  have hInt23 : (630276358895266841746646864452781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (630276358895266841746646864452781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1031461389925273464696529768792798651289 : Int) * 630276358895266841746646864452781640625 = (1031461389925273464696529768792798651289 : Int) * 630276358895266841746646864452781640625 := rfl
  have hBridge26 : ((q11EdgeS002G004082P07U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082P07AtanArgument_exact : q11EdgeS002G004082P07U / q11EdgeS002G004082Y = q11EdgeS002G004082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G004082P07U = N3.frac (31900714562351870267) (25105305393387805625) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (25105305393387805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3715615741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31900714562351870267 : Int) * 40168488629420489 * (3715615741250000000 : Int) = (31900714562351870267 : Int) * 25105305393387805625 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082P07U / q11EdgeS002G004082Y) = N3.frac (31900714562351870267) (3715615741250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082P07AtanArgument = N3.frac (31900714562351870267) (3715615741250000000) := rfl
  have hInt10 : (3715615741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3715615741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31900714562351870267 : Int) * 3715615741250000000 = (31900714562351870267 : Int) * 3715615741250000000 := rfl
  have hBridge13 : (q11EdgeS002G004082P07U / q11EdgeS002G004082Y) = q11EdgeS002G004082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082P07LogK : Int := 1
def q11EdgeS002G004082P07LogDown : Rat := ((899687713031 : Rat) / 1099511627776)
def q11EdgeS002G004082P07LogUp : Rat := ((112460964129 : Rat) / 137438953472)
def q11EdgeS002G004082P07LogY : Rat := ((-199823914745 : Rat) / 1999199340807)
theorem q11EdgeS002G004082P07LogK_exact : logRed q11EdgeS002G004082P07LogArgument = q11EdgeS002G004082P07LogK := by
  have hBridge1 : q11EdgeS002G004082P07LogArgument = N3.frac (1031461389925273464696529768792798651289) (630276358895266841746646864452781640625) := rfl
  have hInt2 : (630276358895266841746646864452781640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (55525227520911359577658665946301519984 : Int) * 1031461389925273464696529768792798651289 + (-90868279519513437820875254262874269855 : Int) * 630276358895266841746646864452781640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082P07LogArgument.num = (1031461389925273464696529768792798651289 : Int) ∧ q11EdgeS002G004082P07LogArgument.den = (630276358895266841746646864452781640625 : Nat) := N3.canonical hInt2 (55525227520911359577658665946301519984) (-90868279519513437820875254262874269855) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1031461389925273464696529768792798651289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1031461389925273464696529768792798651289 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1031461389925273464696529768792798651289 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 630276358895266841746646864452781640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (630276358895266841746646864452781640625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 630276358895266841746646864452781640625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (630276358895266841746646864452781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1260552717790533683493293728905563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1031461389925273464696529768792798651289 : Int) * 1 * (1260552717790533683493293728905563281250 : Int) = (1031461389925273464696529768792798651289 : Int) * 630276358895266841746646864452781640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082P07LogArgument / pow2z (1 : Int)) = N3.frac (1031461389925273464696529768792798651289) (1260552717790533683493293728905563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1260552717790533683493293728905563281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260552717790533683493293728905563281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1031461389925273464696529768792798651289 : Int) * 3 ≤ (4 : Int) * 1260552717790533683493293728905563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1947826701386314339883585609243857171133 rfl
  have hBridge42 : (q11EdgeS002G004082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1260552717790533683493293728905563281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260552717790533683493293728905563281249 rfl
  have hInt45 : (2 : Int) * 1260552717790533683493293728905563281250 ≤ (1031461389925273464696529768792798651289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 573278734194753027103001848567269391367 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G004082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1031461389925273464696529768792798651289 : Int) - (Nat.log2 630276358895266841746646864452781640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G004082P07LogDown_exact : rdn (q11EdgeS002G004082P07LogArgument / pow2z q11EdgeS002G004082P07LogK) = q11EdgeS002G004082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P07LogArgument = N3.frac (1031461389925273464696529768792798651289) (630276358895266841746646864452781640625) := rfl
  have hInt10 : (630276358895266841746646864452781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1260552717790533683493293728905563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1031461389925273464696529768792798651289 : Int) * 1 * (1260552717790533683493293728905563281250 : Int) = (1031461389925273464696529768792798651289 : Int) * 630276358895266841746646864452781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P07LogArgument / pow2z q11EdgeS002G004082P07LogK) = N3.frac (1031461389925273464696529768792798651289) (1260552717790533683493293728905563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1260552717790533683493293728905563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899687713031 : Int) * 1260552717790533683493293728905563281250 ≤ (1031461389925273464696529768792798651289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 856077167366885959230644464725047634514 rfl
  have hInt18 : (1031461389925273464696529768792798651289 : Int) * 1099511627776 < ((899687713031 : Int)+1) * 1260552717790533683493293728905563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404475550423647724262649264180515646735 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082P07LogArgument / pow2z q11EdgeS002G004082P07LogK)) = N3.frac (899687713031) 1099511627776 := root129_rdn_cert (899687713031 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P07LogDown = N3.frac (899687713031) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899687713031 : Int) * 1099511627776 = (899687713031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082P07LogArgument / pow2z q11EdgeS002G004082P07LogK)) = q11EdgeS002G004082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P07LogUp_exact : rup (q11EdgeS002G004082P07LogArgument / pow2z q11EdgeS002G004082P07LogK) = q11EdgeS002G004082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P07LogArgument = N3.frac (1031461389925273464696529768792798651289) (630276358895266841746646864452781640625) := rfl
  have hInt10 : (630276358895266841746646864452781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1260552717790533683493293728905563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1031461389925273464696529768792798651289 : Int) * 1 * (1260552717790533683493293728905563281250 : Int) = (1031461389925273464696529768792798651289 : Int) * 630276358895266841746646864452781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P07LogArgument / pow2z q11EdgeS002G004082P07LogK) = N3.frac (1031461389925273464696529768792798651289) (1260552717790533683493293728905563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1260552717790533683493293728905563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899687713032 : Int)-1) * 1260552717790533683493293728905563281250 < (1031461389925273464696529768792798651289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856077167366885959230644464725047634513 rfl
  have hInt18 : (1031461389925273464696529768792798651289 : Int) * 1099511627776 ≤ (899687713032 : Int) * 1260552717790533683493293728905563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404475550423647724262649264180515646736 rfl
  have hBridge19 : (rup (q11EdgeS002G004082P07LogArgument / pow2z q11EdgeS002G004082P07LogK)) = N3.frac (899687713032) 1099511627776 := root129_rup_cert (899687713032 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P07LogUp = N3.frac (112460964129) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899687713032 : Int) * 137438953472 = (112460964129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082P07LogArgument / pow2z q11EdgeS002G004082P07LogK)) = q11EdgeS002G004082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P07LogY_exact : logCoordinate q11EdgeS002G004082P07LogDown = q11EdgeS002G004082P07LogY := by
  have hBridge1 : q11EdgeS002G004082P07LogDown = N3.frac (899687713031) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((899687713031 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-199823914745 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082P07LogDown - (1 : Rat)) = N3.frac (-199823914745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((899687713031 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1999199340807 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082P07LogDown + (1 : Rat)) = N3.frac (1999199340807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-199823914745 : Int) * 1099511627776 * (1999199340807 : Int) = (-199823914745 : Int) * 1099511627776 * (1999199340807 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082P07LogDown - (1 : Rat)) / (q11EdgeS002G004082P07LogDown + (1 : Rat))) = N3.frac (-199823914745) (1999199340807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082P07LogDown = ((q11EdgeS002G004082P07LogDown - (1 : Rat)) / (q11EdgeS002G004082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082P07LogDown = N3.frac (-199823914745) (1999199340807) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt23 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-199823914745 : Int) * 1999199340807 = (-199823914745 : Int) * 1999199340807 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082P07LogDown = q11EdgeS002G004082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082P07LogH0 : Rat := ((3752191431570628389936109429272177720124415676186779008451511268975990950328816154921672344536942283194836218307585023713388 : Rat) / 3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913)
def q11EdgeS002G004082P07LogH1 : Rat := ((313771200053654717844319907428601841365695060691500656112201028683805028954673562785986694180723219 : Rat) / 935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337)
def q11EdgeS002G004082P07LogH2 : Rat := ((235787215781700306536795877285306895625308056448216618532293950534770264288 : Rat) / 1170517832111473682014845533450068646277513849165715667555693941893335639565)
def q11EdgeS002G004082P07LogH3 : Rat := ((59031627813168994477046646085821849362528380481437 : Rat) / 410009453367404081260693603289099508999278863993359)
def q11EdgeS002G004082P07LogH4 : Rat := ((1641634978490767775750332 : Rat) / 14654926015704858896507913)
def q11EdgeS002G004082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P07LogP1 : Rat := ((39929596904017028415025 : Rat) / 3996798004283143335411249)
def q11EdgeS002G004082P07LogP2 : Rat := ((1594372708917286260711724824132118263645750625 : Rat) / 15974394287041717451715335193081799051919955740001)
def q11EdgeS002G004082P07LogP3 : Rat := ((63662659581832916307988601443009903509220136753981807211220153140625 : Rat) / 63846427206080382655355210915458289796955300863584490957583305921454671249)
def q11EdgeS002G004082P07LogP4 : Rat := ((2542024334940245623845707514495196696231435994508388783296195159440798071229322619687890625 : Rat) / 255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001)
def q11EdgeS002G004082P07LogP5 : Rat := ((101502007014365977332288123455535225868835360566508759509098293618433099434925885905580879363808290637529306640625 : Rat) / 1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249)
def q11EdgeS002G004082P07LogP6 : Rat := ((4052934225032342430311577118565363081014268414321793494516493814970488085535194791132314527932033040667333774184278311499077051025390625 : Rat) / 4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001)
theorem q11EdgeS002G004082P07LogH6_exact : hsum (q11EdgeS002G004082P07LogY ^ 2) 6 0 = q11EdgeS002G004082P07LogH6 := by
  have hBridge1 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt2 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge6 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge8 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082P07LogH5_exact : hsum (q11EdgeS002G004082P07LogY ^ 2) 5 1 = q11EdgeS002G004082P07LogH5 := by
  have hBridge1 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt2 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge6 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge8 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39929596904017028415025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3996798004283143335411249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH6)) = q11EdgeS002G004082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 5 0 q11EdgeS002G004082P07LogH6 q11EdgeS002G004082P07LogH5 q11EdgeS002G004082P07LogH6_exact hBridge32
theorem q11EdgeS002G004082P07LogH4_exact : hsum (q11EdgeS002G004082P07LogY ^ 2) 4 2 = q11EdgeS002G004082P07LogH4 := by
  have hBridge1 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt2 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge6 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge8 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P07LogH4 = N3.frac (1641634978490767775750332) (14654926015704858896507913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43964778047114576689523739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39929596904017028415025 : Int) * (1 : Int) * (43964778047114576689523739 : Int) = (39929596904017028415025 : Int) * 3996798004283143335411249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH5) = N3.frac (39929596904017028415025) (43964778047114576689523739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43964778047114576689523739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14654926015704858896507913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43964778047114576689523739 + (39929596904017028415025 : Int) * 9) * (14654926015704858896507913 : Int) = (1641634978490767775750332 : Int) * 9 * 43964778047114576689523739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH5)) = N3.frac (1641634978490767775750332) (14654926015704858896507913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14654926015704858896507913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14654926015704858896507913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1641634978490767775750332 : Int) * 14654926015704858896507913 = (1641634978490767775750332 : Int) * 14654926015704858896507913 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH5)) = q11EdgeS002G004082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 4 1 q11EdgeS002G004082P07LogH5 q11EdgeS002G004082P07LogH4 q11EdgeS002G004082P07LogH5_exact hBridge32
theorem q11EdgeS002G004082P07LogH3_exact : hsum (q11EdgeS002G004082P07LogY ^ 2) 3 3 = q11EdgeS002G004082P07LogH3 := by
  have hBridge1 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt2 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge6 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge8 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P07LogH3 = N3.frac (59031627813168994477046646085821849362528380481437) (410009453367404081260693603289099508999278863993359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P07LogH4 = N3.frac (1641634978490767775750332) (14654926015704858896507913) := rfl
  have hInt19 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14654926015704858896507913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58572779052486297322956229041299929857039837713337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39929596904017028415025 : Int) * (1641634978490767775750332 : Int) * (58572779052486297322956229041299929857039837713337 : Int) = (65549822954671022012916720645988500784077538300 : Int) * 3996798004283143335411249 * 14654926015704858896507913 := rfl
  have hBridge23 : ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH4) = N3.frac (65549822954671022012916720645988500784077538300) (58572779052486297322956229041299929857039837713337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58572779052486297322956229041299929857039837713337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (410009453367404081260693603289099508999278863993359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58572779052486297322956229041299929857039837713337 + (65549822954671022012916720645988500784077538300 : Int) * 7) * (410009453367404081260693603289099508999278863993359 : Int) = (59031627813168994477046646085821849362528380481437 : Int) * 7 * 58572779052486297322956229041299929857039837713337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH4)) = N3.frac (59031627813168994477046646085821849362528380481437) (410009453367404081260693603289099508999278863993359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (410009453367404081260693603289099508999278863993359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (410009453367404081260693603289099508999278863993359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59031627813168994477046646085821849362528380481437 : Int) * 410009453367404081260693603289099508999278863993359 = (59031627813168994477046646085821849362528380481437 : Int) * 410009453367404081260693603289099508999278863993359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH4)) = q11EdgeS002G004082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 3 2 q11EdgeS002G004082P07LogH4 q11EdgeS002G004082P07LogH3 q11EdgeS002G004082P07LogH4_exact hBridge32
theorem q11EdgeS002G004082P07LogH2_exact : hsum (q11EdgeS002G004082P07LogY ^ 2) 2 4 = q11EdgeS002G004082P07LogH2 := by
  have hBridge1 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt2 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge6 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge8 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P07LogH2 = N3.frac (235787215781700306536795877285306895625308056448216618532293950534770264288) (1170517832111473682014845533450068646277513849165715667555693941893335639565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P07LogH3 = N3.frac (59031627813168994477046646085821849362528380481437) (410009453367404081260693603289099508999278863993359) := rfl
  have hInt19 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (410009453367404081260693603289099508999278863993359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234103566422294736402969106690013729255502769833143133511138788378667127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39929596904017028415025 : Int) * (59031627813168994477046646085821849362528380481437 : Int) * (234103566422294736402969106690013729255502769833143133511138788378667127913 : Int) = (336729871881114026765354119058633273961057323014697004231032431220627275 : Int) * 3996798004283143335411249 * 410009453367404081260693603289099508999278863993359 := rfl
  have hBridge23 : ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH3) = N3.frac (336729871881114026765354119058633273961057323014697004231032431220627275) (234103566422294736402969106690013729255502769833143133511138788378667127913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234103566422294736402969106690013729255502769833143133511138788378667127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1170517832111473682014845533450068646277513849165715667555693941893335639565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234103566422294736402969106690013729255502769833143133511138788378667127913 + (336729871881114026765354119058633273961057323014697004231032431220627275 : Int) * 5) * (1170517832111473682014845533450068646277513849165715667555693941893335639565 : Int) = (235787215781700306536795877285306895625308056448216618532293950534770264288 : Int) * 5 * 234103566422294736402969106690013729255502769833143133511138788378667127913 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH3)) = N3.frac (235787215781700306536795877285306895625308056448216618532293950534770264288) (1170517832111473682014845533450068646277513849165715667555693941893335639565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1170517832111473682014845533450068646277513849165715667555693941893335639565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1170517832111473682014845533450068646277513849165715667555693941893335639565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235787215781700306536795877285306895625308056448216618532293950534770264288 : Int) * 1170517832111473682014845533450068646277513849165715667555693941893335639565 = (235787215781700306536795877285306895625308056448216618532293950534770264288 : Int) * 1170517832111473682014845533450068646277513849165715667555693941893335639565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH3)) = q11EdgeS002G004082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 2 3 q11EdgeS002G004082P07LogH3 q11EdgeS002G004082P07LogH2 q11EdgeS002G004082P07LogH3_exact hBridge32
theorem q11EdgeS002G004082P07LogH1_exact : hsum (q11EdgeS002G004082P07LogY ^ 2) 1 5 = q11EdgeS002G004082P07LogH1 := by
  have hBridge1 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt2 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge6 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge8 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P07LogH1 = N3.frac (313771200053654717844319907428601841365695060691500656112201028683805028954673562785986694180723219) (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P07LogH2 = N3.frac (235787215781700306536795877285306895625308056448216618532293950534770264288) (1170517832111473682014845533450068646277513849165715667555693941893335639565) := rfl
  have hInt19 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1170517832111473682014845533450068646277513849165715667555693941893335639565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39929596904017028415025 : Int) * (235787215781700306536795877285306895625308056448216618532293950534770264288 : Int) * (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 : Int) = (1882977696256755116463083129270246484976454978190833926029421982258512379404077890621065000025440 : Int) * 3996798004283143335411249 * 1170517832111473682014845533450068646277513849165715667555693941893335639565 := rfl
  have hBridge23 : ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH2) = N3.frac (1882977696256755116463083129270246484976454978190833926029421982258512379404077890621065000025440) (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 + (1882977696256755116463083129270246484976454978190833926029421982258512379404077890621065000025440 : Int) * 3) * (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 : Int) = (313771200053654717844319907428601841365695060691500656112201028683805028954673562785986694180723219 : Int) * 3 * 935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH2)) = N3.frac (313771200053654717844319907428601841365695060691500656112201028683805028954673562785986694180723219) (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (313771200053654717844319907428601841365695060691500656112201028683805028954673562785986694180723219 : Int) * 935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 = (313771200053654717844319907428601841365695060691500656112201028683805028954673562785986694180723219 : Int) * 935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH2)) = q11EdgeS002G004082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 1 4 q11EdgeS002G004082P07LogH2 q11EdgeS002G004082P07LogH1 q11EdgeS002G004082P07LogH2_exact hBridge32
theorem q11EdgeS002G004082P07LogH0_exact : hsum (q11EdgeS002G004082P07LogY ^ 2) 0 6 = q11EdgeS002G004082P07LogH0 := by
  have hBridge1 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt2 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge6 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge8 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P07LogH0 = N3.frac (3752191431570628389936109429272177720124415676186779008451511268975990950328816154921672344536942283194836218307585023713388) (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P07LogH1 = N3.frac (313771200053654717844319907428601841365695060691500656112201028683805028954673562785986694180723219) (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337) := rfl
  have hInt19 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39929596904017028415025 : Int) * (313771200053654717844319907428601841365695060691500656112201028683805028954673562785986694180723219 : Int) * (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 : Int) = (12528757538232119081738955664450169038766920439905690965702758308220814841170823610479206241884315838545951083327785965475 : Int) * 3996798004283143335411249 * 935664667072193888183570472897994784642155817139929466558514820104639549725808454686096887542093337 := rfl
  have hBridge23 : ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH1) = N3.frac (12528757538232119081738955664450169038766920439905690965702758308220814841170823610479206241884315838545951083327785965475) (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 + (12528757538232119081738955664450169038766920439905690965702758308220814841170823610479206241884315838545951083327785965475 : Int) * 1) * (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 : Int) = (3752191431570628389936109429272177720124415676186779008451511268975990950328816154921672344536942283194836218307585023713388 : Int) * 1 * 3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH1)) = N3.frac (3752191431570628389936109429272177720124415676186779008451511268975990950328816154921672344536942283194836218307585023713388) (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3752191431570628389936109429272177720124415676186779008451511268975990950328816154921672344536942283194836218307585023713388 : Int) * 3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 = (3752191431570628389936109429272177720124415676186779008451511268975990950328816154921672344536942283194836218307585023713388 : Int) * 3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P07LogY ^ 2) * q11EdgeS002G004082P07LogH1)) = q11EdgeS002G004082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 0 5 q11EdgeS002G004082P07LogH1 q11EdgeS002G004082P07LogH0 q11EdgeS002G004082P07LogH1_exact hBridge32
theorem q11EdgeS002G004082P07LogP0_exact : (q11EdgeS002G004082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P07LogP0 := by
  have hBridge1 : q11EdgeS002G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082P07LogP1_exact : (q11EdgeS002G004082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P07LogP1 := by
  have hBridge1 : q11EdgeS002G004082P07LogP1 = N3.frac (39929596904017028415025) (3996798004283143335411249) := rfl
  have hBridge2 : q11EdgeS002G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt4 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge8 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge10 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39929596904017028415025 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1 * 3996798004283143335411249 := rfl
  have hBridge15 : (q11EdgeS002G004082P07LogP0 * (q11EdgeS002G004082P07LogY ^ 2)) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39929596904017028415025 : Int) * 3996798004283143335411249 = (39929596904017028415025 : Int) * 3996798004283143335411249 := rfl
  have hBridge19 : (q11EdgeS002G004082P07LogP0 * (q11EdgeS002G004082P07LogY ^ 2)) = q11EdgeS002G004082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 0 q11EdgeS002G004082P07LogP0 q11EdgeS002G004082P07LogP1 q11EdgeS002G004082P07LogP0_exact hBridge19
theorem q11EdgeS002G004082P07LogP2_exact : (q11EdgeS002G004082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P07LogP2 := by
  have hBridge1 : q11EdgeS002G004082P07LogP2 = N3.frac (1594372708917286260711724824132118263645750625) (15974394287041717451715335193081799051919955740001) := rfl
  have hBridge2 : q11EdgeS002G004082P07LogP1 = N3.frac (39929596904017028415025) (3996798004283143335411249) := rfl
  have hBridge3 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt4 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge8 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge10 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge9.trans hBridge8
  have hInt11 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15974394287041717451715335193081799051919955740001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39929596904017028415025 : Int) * (39929596904017028415025 : Int) * (15974394287041717451715335193081799051919955740001 : Int) = (1594372708917286260711724824132118263645750625 : Int) * 3996798004283143335411249 * 3996798004283143335411249 := rfl
  have hBridge15 : (q11EdgeS002G004082P07LogP1 * (q11EdgeS002G004082P07LogY ^ 2)) = N3.frac (1594372708917286260711724824132118263645750625) (15974394287041717451715335193081799051919955740001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15974394287041717451715335193081799051919955740001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15974394287041717451715335193081799051919955740001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1594372708917286260711724824132118263645750625 : Int) * 15974394287041717451715335193081799051919955740001 = (1594372708917286260711724824132118263645750625 : Int) * 15974394287041717451715335193081799051919955740001 := rfl
  have hBridge19 : (q11EdgeS002G004082P07LogP1 * (q11EdgeS002G004082P07LogY ^ 2)) = q11EdgeS002G004082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 1 q11EdgeS002G004082P07LogP1 q11EdgeS002G004082P07LogP2 q11EdgeS002G004082P07LogP1_exact hBridge19
theorem q11EdgeS002G004082P07LogP3_exact : (q11EdgeS002G004082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P07LogP3 := by
  have hBridge1 : q11EdgeS002G004082P07LogP3 = N3.frac (63662659581832916307988601443009903509220136753981807211220153140625) (63846427206080382655355210915458289796955300863584490957583305921454671249) := rfl
  have hBridge2 : q11EdgeS002G004082P07LogP2 = N3.frac (1594372708917286260711724824132118263645750625) (15974394287041717451715335193081799051919955740001) := rfl
  have hBridge3 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt4 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge8 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge10 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge9.trans hBridge8
  have hInt11 : (15974394287041717451715335193081799051919955740001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63846427206080382655355210915458289796955300863584490957583305921454671249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1594372708917286260711724824132118263645750625 : Int) * (39929596904017028415025 : Int) * (63846427206080382655355210915458289796955300863584490957583305921454671249 : Int) = (63662659581832916307988601443009903509220136753981807211220153140625 : Int) * 15974394287041717451715335193081799051919955740001 * 3996798004283143335411249 := rfl
  have hBridge15 : (q11EdgeS002G004082P07LogP2 * (q11EdgeS002G004082P07LogY ^ 2)) = N3.frac (63662659581832916307988601443009903509220136753981807211220153140625) (63846427206080382655355210915458289796955300863584490957583305921454671249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63846427206080382655355210915458289796955300863584490957583305921454671249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63846427206080382655355210915458289796955300863584490957583305921454671249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63662659581832916307988601443009903509220136753981807211220153140625 : Int) * 63846427206080382655355210915458289796955300863584490957583305921454671249 = (63662659581832916307988601443009903509220136753981807211220153140625 : Int) * 63846427206080382655355210915458289796955300863584490957583305921454671249 := rfl
  have hBridge19 : (q11EdgeS002G004082P07LogP2 * (q11EdgeS002G004082P07LogY ^ 2)) = q11EdgeS002G004082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 2 q11EdgeS002G004082P07LogP2 q11EdgeS002G004082P07LogP3 q11EdgeS002G004082P07LogP2_exact hBridge19
theorem q11EdgeS002G004082P07LogP4_exact : (q11EdgeS002G004082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P07LogP4 := by
  have hBridge1 : q11EdgeS002G004082P07LogP4 = N3.frac (2542024334940245623845707514495196696231435994508388783296195159440798071229322619687890625) (255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001) := rfl
  have hBridge2 : q11EdgeS002G004082P07LogP3 = N3.frac (63662659581832916307988601443009903509220136753981807211220153140625) (63846427206080382655355210915458289796955300863584490957583305921454671249) := rfl
  have hBridge3 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt4 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge8 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge10 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge9.trans hBridge8
  have hInt11 : (63846427206080382655355210915458289796955300863584490957583305921454671249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63662659581832916307988601443009903509220136753981807211220153140625 : Int) * (39929596904017028415025 : Int) * (255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001 : Int) = (2542024334940245623845707514495196696231435994508388783296195159440798071229322619687890625 : Int) * 63846427206080382655355210915458289796955300863584490957583305921454671249 * 3996798004283143335411249 := rfl
  have hBridge15 : (q11EdgeS002G004082P07LogP3 * (q11EdgeS002G004082P07LogY ^ 2)) = N3.frac (2542024334940245623845707514495196696231435994508388783296195159440798071229322619687890625) (255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2542024334940245623845707514495196696231435994508388783296195159440798071229322619687890625 : Int) * 255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001 = (2542024334940245623845707514495196696231435994508388783296195159440798071229322619687890625 : Int) * 255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001 := rfl
  have hBridge19 : (q11EdgeS002G004082P07LogP3 * (q11EdgeS002G004082P07LogY ^ 2)) = q11EdgeS002G004082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 3 q11EdgeS002G004082P07LogP3 q11EdgeS002G004082P07LogP4 q11EdgeS002G004082P07LogP3_exact hBridge19
theorem q11EdgeS002G004082P07LogP5_exact : (q11EdgeS002G004082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P07LogP5 := by
  have hBridge1 : q11EdgeS002G004082P07LogP5 = N3.frac (101502007014365977332288123455535225868835360566508759509098293618433099434925885905580879363808290637529306640625) (1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249) := rfl
  have hBridge2 : q11EdgeS002G004082P07LogP4 = N3.frac (2542024334940245623845707514495196696231435994508388783296195159440798071229322619687890625) (255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001) := rfl
  have hBridge3 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt4 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge8 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge10 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge9.trans hBridge8
  have hInt11 : (255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2542024334940245623845707514495196696231435994508388783296195159440798071229322619687890625 : Int) * (39929596904017028415025 : Int) * (1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249 : Int) = (101502007014365977332288123455535225868835360566508759509098293618433099434925885905580879363808290637529306640625 : Int) * 255181272837871060413701038063089486720587950129071672697776769119447149925220487641662787511480001 * 3996798004283143335411249 := rfl
  have hBridge15 : (q11EdgeS002G004082P07LogP4 * (q11EdgeS002G004082P07LogY ^ 2)) = N3.frac (101502007014365977332288123455535225868835360566508759509098293618433099434925885905580879363808290637529306640625) (1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101502007014365977332288123455535225868835360566508759509098293618433099434925885905580879363808290637529306640625 : Int) * 1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249 = (101502007014365977332288123455535225868835360566508759509098293618433099434925885905580879363808290637529306640625 : Int) * 1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249 := rfl
  have hBridge19 : (q11EdgeS002G004082P07LogP4 * (q11EdgeS002G004082P07LogY ^ 2)) = q11EdgeS002G004082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 4 q11EdgeS002G004082P07LogP4 q11EdgeS002G004082P07LogP5 q11EdgeS002G004082P07LogP4_exact hBridge19
theorem q11EdgeS002G004082P07LogP6_exact : (q11EdgeS002G004082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P07LogP6 := by
  have hBridge1 : q11EdgeS002G004082P07LogP6 = N3.frac (4052934225032342430311577118565363081014268414321793494516493814970488085535194791132314527932033040667333774184278311499077051025390625) (4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001) := rfl
  have hBridge2 : q11EdgeS002G004082P07LogP5 = N3.frac (101502007014365977332288123455535225868835360566508759509098293618433099434925885905580879363808290637529306640625) (1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249) := rfl
  have hBridge3 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hInt4 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge8 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge10 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge9.trans hBridge8
  have hInt11 : (1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101502007014365977332288123455535225868835360566508759509098293618433099434925885905580879363808290637529306640625 : Int) * (39929596904017028415025 : Int) * (4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001 : Int) = (4052934225032342430311577118565363081014268414321793494516493814970488085535194791132314527932033040667333774184278311499077051025390625 : Int) * 1019908002008835346596646492802107513932449660658238177496129593818482764223903272175779946807743082006260981970251973931249 * 3996798004283143335411249 := rfl
  have hBridge15 : (q11EdgeS002G004082P07LogP5 * (q11EdgeS002G004082P07LogY ^ 2)) = N3.frac (4052934225032342430311577118565363081014268414321793494516493814970488085535194791132314527932033040667333774184278311499077051025390625) (4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4052934225032342430311577118565363081014268414321793494516493814970488085535194791132314527932033040667333774184278311499077051025390625 : Int) * 4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001 = (4052934225032342430311577118565363081014268414321793494516493814970488085535194791132314527932033040667333774184278311499077051025390625 : Int) * 4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001 := rfl
  have hBridge19 : (q11EdgeS002G004082P07LogP5 * (q11EdgeS002G004082P07LogY ^ 2)) = q11EdgeS002G004082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07LogY ^ 2) 5 q11EdgeS002G004082P07LogP5 q11EdgeS002G004082P07LogP6 q11EdgeS002G004082P07LogP5_exact hBridge19
def q11EdgeS002G004082P07LogPositive : QI := ⟨((270795152373 : Rat) / 549755813888), ((135397576187 : Rat) / 274877906944)⟩
theorem q11EdgeS002G004082P07LogPositive_exact : logPos q11EdgeS002G004082P07LogArgument q11EdgeS002G004082P07LogK = q11EdgeS002G004082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082P07LogArgument q11EdgeS002G004082P07LogK q11EdgeS002G004082P07LogDown q11EdgeS002G004082P07LogUp q11EdgeS002G004082P07LogY q11EdgeS002G004082P07LogH0 q11EdgeS002G004082P07LogP6 q11EdgeS002G004082P07LogPositive
    q11EdgeS002G004082P07LogDown_exact q11EdgeS002G004082P07LogUp_exact q11EdgeS002G004082P07LogY_exact q11EdgeS002G004082P07LogH0_exact q11EdgeS002G004082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P07LogDown = N3.frac (899687713031) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P07LogUp = N3.frac (112460964129) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G004082P07LogY = N3.frac (-199823914745) (1999199340807) := rfl
  have hBridge7 : q11EdgeS002G004082P07LogH0 = N3.frac (3752191431570628389936109429272177720124415676186779008451511268975990950328816154921672344536942283194836218307585023713388) (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913) := rfl
  have hBridge8 : q11EdgeS002G004082P07LogP6 = N3.frac (4052934225032342430311577118565363081014268414321793494516493814970488085535194791132314527932033040667333774184278311499077051025390625) (4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (899687713031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899687713030 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1999199340807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999199340806 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-199823914745 : Int) * 1 < (0 : Int) * 1999199340807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199823914744 rfl
  have hBridge16 : q11EdgeS002G004082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082P07LogY) = N3.frac (199823914745) (1999199340807) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-199823914745) (1999199340807))
  have hInt18 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-199823914745 : Int) * (3752191431570628389936109429272177720124415676186779008451511268975990950328816154921672344536942283194836218307585023713388 : Int) * (7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 : Int) = (-749777580729088748836669746591874248146629708871288455280970422278265179110396889057846966727574221300110598711333077965342847027106060 : Int) * 1999199340807 * 3739662674032396270854370473607727551085648755746873317485808510667770135487645331311193138295057967356290267224257237747913 := rfl
  have hBridge22 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0) = N3.frac (-749777580729088748836669746591874248146629708871288455280970422278265179110396889057846966727574221300110598711333077965342847027106060) (7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-749777580729088748836669746591874248146629708871288455280970422278265179110396889057846966727574221300110598711333077965342847027106060 : Int) * (7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 : Int) = (-1499555161458177497673339493183748496293259417742576910561940844556530358220793778115693933455148442600221197422666155930685694054212120 : Int) * 1 * 7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) = N3.frac (-1499555161458177497673339493183748496293259417742576910561940844556530358220793778115693933455148442600221197422666155930685694054212120) (7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8149468753836948827063240478169582414448011265026189066883945491701910412375879614788561005678476861083314840507219412016827249291636076893634143143986445880807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199823914745 : Int) * (4052934225032342430311577118565363081014268414321793494516493814970488085535194791132314527932033040667333774184278311499077051025390625 : Int) * (8149468753836948827063240478169582414448011265026189066883945491701910412375879614788561005678476861083314840507219412016827249291636076893634143143986445880807 : Int) = (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625 : Int) * 1999199340807 * 4076366266981321257143529380944450593919183484591090348608726321595658525401565601151857906049992759051716515648951836832900873690507056602667220001 := rfl
  have hBridge32 : ((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) = N3.frac (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625) (8149468753836948827063240478169582414448011265026189066883945491701910412375879614788561005678476861083314840507219412016827249291636076893634143143986445880807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1999199340807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-199823914745 : Int) * (-199823914745 : Int) * (3996798004283143335411249 : Int) = (39929596904017028415025 : Int) * 1999199340807 * 1999199340807 := rfl
  have hBridge37 : (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) = N3.frac (39929596904017028415025) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082P07LogY ^ 2) = (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogY) := pow_two q11EdgeS002G004082P07LogY
  have hBridge39 : (q11EdgeS002G004082P07LogY ^ 2) = N3.frac (39929596904017028415025) (3996798004283143335411249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3996798004283143335411249 - (39929596904017028415025 : Int) * 1) * (3996798004283143335411249 : Int) = (3956868407379126306996224 : Int) * 1 * 3996798004283143335411249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2)) = N3.frac (3956868407379126306996224) (3996798004283143335411249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8149468753836948827063240478169582414448011265026189066883945491701910412375879614788561005678476861083314840507219412016827249291636076893634143143986445880807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3996798004283143335411249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8068052329495795451978420295680010274770262233354451556242118323567146936696609829312869459699765296687386392458248380096820909958265710486283280796900741087232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3956868407379126306996224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625 : Int) * 3996798004283143335411249 * (8068052329495795451978420295680010274770262233354451556242118323567146936696609829312869459699765296687386392458248380096820909958265710486283280796900741087232 : Int) = (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625 : Int) * 8149468753836948827063240478169582414448011265026189066883945491701910412375879614788561005678476861083314840507219412016827249291636076893634143143986445880807 * (3956868407379126306996224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))) = N3.frac (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625) (8068052329495795451978420295680010274770262233354451556242118323567146936696609829312869459699765296687386392458248380096820909958265710486283280796900741087232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8068052329495795451978420295680010274770262233354451556242118323567146936696609829312869459699765296687386392458248380096820909958265710486283280796900741087232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4034026164747897725989210147840005137385131116677225778121059161783573468348304914656434729849882648343693196229124190048410454979132855243141640398450370543616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625 : Int) * (4034026164747897725989210147840005137385131116677225778121059161783573468348304914656434729849882648343693196229124190048410454979132855243141640398450370543616 : Int) = (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625 : Int) * 1 * 8068052329495795451978420295680010274770262233354451556242118323567146936696609829312869459699765296687386392458248380096820909958265710486283280796900741087232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2)))) = N3.frac (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625) (4034026164747897725989210147840005137385131116677225778121059161783573468348304914656434729849882648343693196229124190048410454979132855243141640398450370543616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G004082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G004082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G004082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((112460964129 : Int) * 1099511627776 - (899687713031 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G004082P07LogUp - q11EdgeS002G004082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899687713031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (899687713031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (899687713031 : Int) = (1 : Int) * 1099511627776 * (899687713031 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082P07LogUp - q11EdgeS002G004082P07LogDown) / q11EdgeS002G004082P07LogDown) = N3.frac (1) (899687713031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4034026164747897725989210147840005137385131116677225778121059161783573468348304914656434729849882648343693196229124190048410454979132855243141640398450370543616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1499555161458177497673339493183748496293259417742576910561940844556530358220793778115693933455148442600221197422666155930685694054212120 : Int) * 4034026164747897725989210147840005137385131116677225778121059161783573468348304914656434729849882648343693196229124190048410454979132855243141640398450370543616 - (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625 : Int) * 7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791) * (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 : Int) = (-8900313665253159709277626954002126224079213437075650173532149514850763639408591033631967993212806058373270429677032512971460852224197851379998924886121747474195 : Int) * 7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 * 4034026164747897725989210147840005137385131116677225778121059161783573468348304914656434729849882648343693196229124190048410454979132855243141640398450370543616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))))) = N3.frac (-8900313665253159709277626954002126224079213437075650173532149514850763639408591033631967993212806058373270429677032512971460852224197851379998924886121747474195) (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8900313665253159709277626954002126224079213437075650173532149514850763639408591033631967993212806058373270429677032512971460852224197851379998924886121747474195 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776) * (21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 : Int) = (10422515307019921553885905038928828952177883503167140598167099951508511044072936368002625652381959956443380869844364069844321101236094364783211987164700266342845969365442752721 : Int) * 44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))))) + ((q11EdgeS002G004082P07LogK : Rat) * L2.lo)) = N3.frac (10422515307019921553885905038928828952177883503167140598167099951508511044072936368002625652381959956443380869844364069844321101236094364783211987164700266342845969365442752721) (21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4034026164747897725989210147840005137385131116677225778121059161783573468348304914656434729849882648343693196229124190048410454979132855243141640398450370543616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1499555161458177497673339493183748496293259417742576910561940844556530358220793778115693933455148442600221197422666155930685694054212120 : Int) * 4034026164747897725989210147840005137385131116677225778121059161783573468348304914656434729849882648343693196229124190048410454979132855243141640398450370543616 + (809873183049955438662226689926697869010565699751984400243759485078982615895023031640191700244015491472832421999058311236344125790283671080322265625 : Int) * 7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791) * (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 : Int) = (-8900313665235342499250527934351557236900826083957417728137605858045400930736853416082277486516721840967902088864630199687481569376998280612612684122354657630445 : Int) * 7476331152766109541254662477531533311231681409687088889268965601104436482247501623849948439060141476204548826739684947345826346839985791 * 4034026164747897725989210147840005137385131116677225778121059161783573468348304914656434729849882648343693196229124190048410454979132855243141640398450370543616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))))) = N3.frac (-8900313665235342499250527934351557236900826083957417728137605858045400930736853416082277486516721840967902088864630199687481569376998280612612684122354657630445) (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899687713031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8900313665235342499250527934351557236900826083957417728137605858045400930736853416082277486516721840967902088864630199687481569376998280612612684122354657630445 : Int) * 899687713031 + (1 : Int) * 44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776) * (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 : Int) = (-8900313665186020621037106232591287405504705092653008648636246921408695385616352880522450587492631080534673969900255109382536237428156594348129522137151932045549 : Int) * 44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 * 899687713031 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))))) + ((q11EdgeS002G004082P07LogUp - q11EdgeS002G004082P07LogDown) / q11EdgeS002G004082P07LogDown)) = N3.frac (-8900313665186020621037106232591287405504705092653008648636246921408695385616352880522450587492631080534673969900255109382536237428156594348129522137151932045549) (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8900313665186020621037106232591287405504705092653008648636246921408695385616352880522450587492631080534673969900255109382536237428156594348129522137151932045549 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776) * (21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 : Int) = (10422515307051935965948023096763008684290953827134540949408754841438052506661995150527276566513127526509745750313269572507316077258128830154535533456881413363338789172677971759 : Int) * 44374287812226874985881311626240056511236442283449483559331650779619308151831354061220782028348709131780625158520366090532515004770461407674558044382954075979776 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))))) + ((q11EdgeS002G004082P07LogUp - q11EdgeS002G004082P07LogDown) / q11EdgeS002G004082P07LogDown)) + ((q11EdgeS002G004082P07LogK : Rat) * L2.hi)) = N3.frac (10422515307051935965948023096763008684290953827134540949408754841438052506661995150527276566513127526509745750313269572507316077258128830154535533456881413363338789172677971759) (21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541590304746 : Int) * 21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 ≤ (10422515307019921553885905038928828952177883503167140598167099951508511044072936368002625652381959956443380869844364069844321101236094364783211987164700266342845969365442752721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1877010345033305258859651913059690553210032747426467006130767906049829907374154753778741588693459716634798717768614670188242348815067565892287245024551421438590847208963178496 rfl
  have hInt115 : (10422515307019921553885905038928828952177883503167140598167099951508511044072936368002625652381959956443380869844364069844321101236094364783211987164700266342845969365442752721 : Int) * 1099511627776 < ((541590304746 : Int)+1) * 21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19282298952636522672487866829616117643447358935889517509694337179141566878281512580406277917927285528240453604676475666865302174791452804435928375198948866561409152791036821503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))))) + ((q11EdgeS002G004082P07LogK : Rat) * L2.lo))) = N3.frac (541590304746) 1099511627776 := root129_rdn_cert (541590304746 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541590304748 : Int)-1) * 21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 < (10422515307051935965948023096763008684290953827134540949408754841438052506661995150527276566513127526509745750313269572507316077258128830154535533456881413363338789172677971759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15917919366074511923054799515773454347108667616896593252765906301438262463146196862120177821164096543285505781436633178431902088806403850837053886761883869412041073796247977983 rfl
  have hInt119 : (10422515307051935965948023096763008684290953827134540949408754841438052506661995150527276566513127526509745750313269572507316077258128830154535533456881413363338789172677971759 : Int) * 1099511627776 ≤ (541590304748 : Int) * 21159309297669827931347518742675808196657391683315984515825105085191396785655667334185019506620745244875252322445090337053544523606520370328215620223500288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5241389931595316008292719226902353849548724066419391263059198783753134322509470472064841685456648701589746541008457158621642434800116519491161733461616418587958926203752022016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))))) + ((q11EdgeS002G004082P07LogUp - q11EdgeS002G004082P07LogDown) / q11EdgeS002G004082P07LogDown)) + ((q11EdgeS002G004082P07LogK : Rat) * L2.hi))) = N3.frac (541590304748) 1099511627776 := root129_rup_cert (541590304748 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082P07LogPositive.lo = N3.frac (270795152373) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G004082P07LogPositive.hi = N3.frac (135397576187) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541590304746 : Int) * 549755813888 = (270795152373 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))))) + ((q11EdgeS002G004082P07LogK : Rat) * L2.lo))) = q11EdgeS002G004082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541590304748 : Int) * 274877906944 = (135397576187 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082P07LogY * q11EdgeS002G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P07LogY) * q11EdgeS002G004082P07LogP6) / ((1 : Rat) - (q11EdgeS002G004082P07LogY ^ 2))))) + ((q11EdgeS002G004082P07LogUp - q11EdgeS002G004082P07LogDown) / q11EdgeS002G004082P07LogDown)) + ((q11EdgeS002G004082P07LogK : Rat) * L2.hi))) = q11EdgeS002G004082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082P07LogValue : QI := ⟨((270795152373 : Rat) / 549755813888), ((135397576187 : Rat) / 274877906944)⟩
theorem q11EdgeS002G004082P07LogValue_exact : logI q11EdgeS002G004082P07LogArgument = q11EdgeS002G004082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082P07LogArgument q11EdgeS002G004082P07LogK q11EdgeS002G004082P07LogPositive q11EdgeS002G004082P07LogValue q11EdgeS002G004082P07LogK_exact q11EdgeS002G004082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P07LogArgument = N3.frac (1031461389925273464696529768792798651289) (630276358895266841746646864452781640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (630276358895266841746646864452781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630276358895266841746646864452781640624 rfl
  have hInt7 : (0 : Int) * 630276358895266841746646864452781640625 < (1031461389925273464696529768792798651289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031461389925273464696529768792798651288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P07LogPositive.lo = N3.frac (270795152373) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G004082P07LogPositive.hi = N3.frac (135397576187) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G004082P07LogValue.lo = N3.frac (270795152373) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G004082P07LogValue.hi = N3.frac (135397576187) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (270795152373 : Int) * 549755813888 = (270795152373 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G004082P07LogPositive.lo = q11EdgeS002G004082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135397576187 : Int) * 274877906944 = (135397576187 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G004082P07LogPositive.hi = q11EdgeS002G004082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082P07AtanMagnitude : Rat := ((31900714562351870267 : Rat) / 3715615741250000000)
def q11EdgeS002G004082P07AtanReduced : Rat := ((3715615741250000000 : Rat) / 31900714562351870267)
def q11EdgeS002G004082P07AtanRatio : Rat := ((3715615741250000000 : Rat) / 31900714562351870267)
def q11EdgeS002G004082P07AtanDown : Rat := ((128064927945 : Rat) / 1099511627776)
def q11EdgeS002G004082P07AtanUp : Rat := ((64032463973 : Rat) / 549755813888)
def q11EdgeS002G004082P07AtanIndex : Nat := 0
theorem q11EdgeS002G004082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082P07AtanArgument = q11EdgeS002G004082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082P07AtanArgument = N3.frac (31900714562351870267) (3715615741250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3715615741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3715615741249999999 rfl
  have hInt5 : (0 : Int) * 3715615741250000000 ≤ (31900714562351870267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31900714562351870267 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082P07AtanMagnitude = N3.frac (31900714562351870267) (3715615741250000000) := rfl
  have hInt8 : (3715615741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3715615741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31900714562351870267 : Int) * 3715615741250000000 = (31900714562351870267 : Int) * 3715615741250000000 := rfl
  have hBridge11 : q11EdgeS002G004082P07AtanArgument = q11EdgeS002G004082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082P07AtanMagnitude = q11EdgeS002G004082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G004082P07AtanMagnitude = N3.frac (31900714562351870267) (3715615741250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3715615741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3715615741249999999 rfl
  have hInt5 : (1 : Int) * 3715615741250000000 < (31900714562351870267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28185098821101870266 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3715615741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3715615741250000000 * (31900714562351870267 : Int) = (3715615741250000000 : Int) * 1 * (31900714562351870267 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082P07AtanMagnitude) = N3.frac (3715615741250000000) (31900714562351870267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082P07AtanReduced = N3.frac (3715615741250000000) (31900714562351870267) := rfl
  have hInt14 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3715615741250000000 : Int) * 31900714562351870267 = (3715615741250000000 : Int) * 31900714562351870267 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082P07AtanMagnitude) = q11EdgeS002G004082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082P07AtanIndex_exact : atIdx q11EdgeS002G004082P07AtanReduced = q11EdgeS002G004082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G004082P07AtanReduced = N3.frac (3715615741250000000) (31900714562351870267) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31900714562351870267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31900714562351870266 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3715615741250000000 : Int) * 8 < (1 : Int) * 31900714562351870267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2175788632351870266 rfl
  have hBridge13 : q11EdgeS002G004082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082P07AtanIndex]
theorem q11EdgeS002G004082P07AtanRatio_exact : (q11EdgeS002G004082P07AtanReduced - (q11EdgeS002G004082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082P07AtanReduced * ((q11EdgeS002G004082P07AtanIndex : Rat) / 4)) = q11EdgeS002G004082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G004082P07AtanReduced = N3.frac (3715615741250000000) (31900714562351870267) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3715615741250000000 : Int) * 1 - (0 : Int) * 31900714562351870267) * (31900714562351870267 : Int) = (3715615741250000000 : Int) * 31900714562351870267 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082P07AtanReduced - ((q11EdgeS002G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3715615741250000000) (31900714562351870267) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3715615741250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31900714562351870267 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082P07AtanReduced * ((q11EdgeS002G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082P07AtanReduced * ((q11EdgeS002G004082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3715615741250000000 : Int) * 1 * (31900714562351870267 : Int) = (3715615741250000000 : Int) * 31900714562351870267 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P07AtanReduced - ((q11EdgeS002G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P07AtanReduced * ((q11EdgeS002G004082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3715615741250000000) (31900714562351870267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082P07AtanRatio = N3.frac (3715615741250000000) (31900714562351870267) := rfl
  have hInt35 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31900714562351870267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3715615741250000000 : Int) * 31900714562351870267 = (3715615741250000000 : Int) * 31900714562351870267 := rfl
  have hBridge38 : ((q11EdgeS002G004082P07AtanReduced - ((q11EdgeS002G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P07AtanReduced * ((q11EdgeS002G004082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082P07AtanDown_exact : rdn q11EdgeS002G004082P07AtanRatio = q11EdgeS002G004082P07AtanDown := by
  have hBridge1 : q11EdgeS002G004082P07AtanRatio = N3.frac (3715615741250000000) (31900714562351870267) := rfl
  have hInt2 : 0 < (31900714562351870267 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (128064927945 : Int) * 31900714562351870267 ≤ (3715615741250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30311853480657088685 rfl
  have hInt4 : (3715615741250000000 : Int) * 1099511627776 < ((128064927945 : Int)+1) * 31900714562351870267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588861081694781581 rfl
  have hBridge5 : (rdn q11EdgeS002G004082P07AtanRatio) = N3.frac (128064927945) 1099511627776 := root129_rdn_cert (128064927945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128064927945 : Int) * 1099511627776 = (128064927945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082P07AtanRatio) = q11EdgeS002G004082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082P07AtanUp_exact : rup q11EdgeS002G004082P07AtanRatio = q11EdgeS002G004082P07AtanUp := by
  have hBridge1 : q11EdgeS002G004082P07AtanRatio = N3.frac (3715615741250000000) (31900714562351870267) := rfl
  have hInt2 : 0 < (31900714562351870267 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((128064927946 : Int)-1) * 31900714562351870267 < (3715615741250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30311853480657088684 rfl
  have hInt4 : (3715615741250000000 : Int) * 1099511627776 ≤ (128064927946 : Int) * 31900714562351870267 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1588861081694781582 rfl
  have hBridge5 : (rup q11EdgeS002G004082P07AtanRatio) = N3.frac (128064927946) 1099511627776 := root129_rup_cert (128064927946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P07AtanUp = N3.frac (64032463973) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128064927946 : Int) * 549755813888 = (64032463973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082P07AtanRatio) = q11EdgeS002G004082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082P07AtanH0 : Rat := ((197941346792766077300403942979582105158628985872359034975864251597701359490466857873272362842684771010140191146638174307977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G004082P07AtanH1 : Rat := ((163145083448224768356152980774323082281208255529623247606296870490927338028814324328714845468800597 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G004082P07AtanH2 : Rat := ((134742655180308845732301946218186751284590009281142984755071749597332468877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G004082P07AtanH3 : Rat := ((15908768676963753312560541596907154470282370039911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G004082P07AtanH4 : Rat := ((13150578383834898544460711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G004082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P07AtanP1 : Rat := ((16400625769558041923025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G004082P07AtanP2 : Rat := ((268980525633091314847203669650303440025150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G004082P07AtanP3 : Rat := ((4411448940207344867193706384970889087001323509427863434140280640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G004082P07AtanP4 : Rat := ((72350523169854093881886888623891537021361165190582336586495187663830925911932553937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G004082P07AtanP5 : Rat := ((1186593854740515241170989545166745537676763858558953830662711729922241981539203335838112554072115645787119140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G004082P07AtanP6 : Rat := ((19460881752056506189235225507253696925714314505335828295337190046176500072612512862574833545595140974405100175512743470634160400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G004082P07AtanH6_exact : hsum (-q11EdgeS002G004082P07AtanDown ^ 2) 6 0 = q11EdgeS002G004082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge8 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (-16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082P07AtanH5_exact : hsum (-q11EdgeS002G004082P07AtanDown ^ 2) 5 1 = q11EdgeS002G004082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge8 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (-16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16400625769558041923025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH6)) = q11EdgeS002G004082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P07AtanDown ^ 2) 5 0 q11EdgeS002G004082P07AtanH6 q11EdgeS002G004082P07AtanH5 q11EdgeS002G004082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_faee50c6893af24b : q11EdgeS002G004082P07AtanH4 = N3.frac (13150578383834898544460711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanH4_exact : hsum (-q11EdgeS002G004082P07AtanDown ^ 2) 4 2 = q11EdgeS002G004082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge8 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (-16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P07AtanH4 = N3.frac (13150578383834898544460711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_faee50c6893af24b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16400625769558041923025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16400625769558041923025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH5) = N3.frac (-16400625769558041923025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16400625769558041923025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13150578383834898544460711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH5)) = N3.frac (13150578383834898544460711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13150578383834898544460711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13150578383834898544460711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH5)) = q11EdgeS002G004082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P07AtanDown ^ 2) 4 1 q11EdgeS002G004082P07AtanH5 q11EdgeS002G004082P07AtanH4 q11EdgeS002G004082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2758f176abd15fbe : q11EdgeS002G004082P07AtanH3 = N3.frac (15908768676963753312560541596907154470282370039911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanH3_exact : hsum (-q11EdgeS002G004082P07AtanDown ^ 2) 3 3 = q11EdgeS002G004082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge8 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (-16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P07AtanH3 = N3.frac (15908768676963753312560541596907154470282370039911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2758f176abd15fbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P07AtanH4 = N3.frac (13150578383834898544460711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_faee50c6893af24b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16400625769558041923025 : Int) * (13150578383834898544460711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-23964190525168398239998794710279820847555418975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH4) = N3.frac (-23964190525168398239998794710279820847555418975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-23964190525168398239998794710279820847555418975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15908768676963753312560541596907154470282370039911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH4)) = N3.frac (15908768676963753312560541596907154470282370039911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15908768676963753312560541596907154470282370039911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15908768676963753312560541596907154470282370039911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH4)) = q11EdgeS002G004082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P07AtanDown ^ 2) 3 2 q11EdgeS002G004082P07AtanH4 q11EdgeS002G004082P07AtanH3 q11EdgeS002G004082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6ebb8915a99cc9ce : q11EdgeS002G004082P07AtanH2 = N3.frac (134742655180308845732301946218186751284590009281142984755071749597332468877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanH2_exact : hsum (-q11EdgeS002G004082P07AtanDown ^ 2) 2 4 = q11EdgeS002G004082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge8 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (-16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P07AtanH2 = N3.frac (134742655180308845732301946218186751284590009281142984755071749597332468877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ebb8915a99cc9ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P07AtanH3 = N3.frac (15908768676963753312560541596907154470282370039911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2758f176abd15fbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-16400625769558041923025 : Int) * (15908768676963753312560541596907154470282370039911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-260913761525349529122392267803594886825250155655935004058385580439850775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH3) = N3.frac (-260913761525349529122392267803594886825250155655935004058385580439850775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-260913761525349529122392267803594886825250155655935004058385580439850775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134742655180308845732301946218186751284590009281142984755071749597332468877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH3)) = N3.frac (134742655180308845732301946218186751284590009281142984755071749597332468877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134742655180308845732301946218186751284590009281142984755071749597332468877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134742655180308845732301946218186751284590009281142984755071749597332468877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH3)) = q11EdgeS002G004082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P07AtanDown ^ 2) 2 3 q11EdgeS002G004082P07AtanH3 q11EdgeS002G004082P07AtanH2 q11EdgeS002G004082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06e69b0c17f832da : q11EdgeS002G004082P07AtanH1 = N3.frac (163145083448224768356152980774323082281208255529623247606296870490927338028814324328714845468800597) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanH1_exact : hsum (-q11EdgeS002G004082P07AtanDown ^ 2) 1 5 = q11EdgeS002G004082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge8 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (-16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P07AtanH1 = N3.frac (163145083448224768356152980774323082281208255529623247606296870490927338028814324328714845468800597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06e69b0c17f832da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P07AtanH2 = N3.frac (134742655180308845732301946218186751284590009281142984755071749597332468877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ebb8915a99cc9ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-16400625769558041923025 : Int) * (134742655180308845732301946218186751284590009281142984755071749597332468877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-441972772561769329421230200244143514399997563946338559875111103794526952098332674351078408438585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH2) = N3.frac (-441972772561769329421230200244143514399997563946338559875111103794526952098332674351078408438585) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-441972772561769329421230200244143514399997563946338559875111103794526952098332674351078408438585 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163145083448224768356152980774323082281208255529623247606296870490927338028814324328714845468800597 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH2)) = N3.frac (163145083448224768356152980774323082281208255529623247606296870490927338028814324328714845468800597) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163145083448224768356152980774323082281208255529623247606296870490927338028814324328714845468800597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163145083448224768356152980774323082281208255529623247606296870490927338028814324328714845468800597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH2)) = q11EdgeS002G004082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P07AtanDown ^ 2) 1 4 q11EdgeS002G004082P07AtanH2 q11EdgeS002G004082P07AtanH1 q11EdgeS002G004082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86d26c73984adc1c : q11EdgeS002G004082P07AtanH0 = N3.frac (197941346792766077300403942979582105158628985872359034975864251597701359490466857873272362842684771010140191146638174307977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanH0_exact : hsum (-q11EdgeS002G004082P07AtanDown ^ 2) 0 6 = q11EdgeS002G004082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge8 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (-16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P07AtanH0 = N3.frac (197941346792766077300403942979582105158628985872359034975864251597701359490466857873272362842684771010140191146638174307977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86d26c73984adc1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P07AtanH1 = N3.frac (163145083448224768356152980774323082281208255529623247606296870490927338028814324328714845468800597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06e69b0c17f832da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-16400625769558041923025 : Int) * (163145083448224768356152980774323082281208255529623247606296870490927338028814324328714845468800597 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-891893819925884103101833264649809164758360175491175512096518855928507404829914113210329359885842010424353095263382681975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH1) = N3.frac (-891893819925884103101833264649809164758360175491175512096518855928507404829914113210329359885842010424353095263382681975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-891893819925884103101833264649809164758360175491175512096518855928507404829914113210329359885842010424353095263382681975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (197941346792766077300403942979582105158628985872359034975864251597701359490466857873272362842684771010140191146638174307977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH1)) = N3.frac (197941346792766077300403942979582105158628985872359034975864251597701359490466857873272362842684771010140191146638174307977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (197941346792766077300403942979582105158628985872359034975864251597701359490466857873272362842684771010140191146638174307977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (197941346792766077300403942979582105158628985872359034975864251597701359490466857873272362842684771010140191146638174307977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P07AtanDown ^ 2)) * q11EdgeS002G004082P07AtanH1)) = q11EdgeS002G004082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P07AtanDown ^ 2) 0 5 q11EdgeS002G004082P07AtanH1 q11EdgeS002G004082P07AtanH0 q11EdgeS002G004082P07AtanH1_exact hBridge33
theorem q11EdgeS002G004082P07AtanP0_exact : (q11EdgeS002G004082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6b8f0994d6c3a14f : q11EdgeS002G004082P07AtanP1 = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanP1_exact : (q11EdgeS002G004082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G004082P07AtanP1 = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b8f0994d6c3a14f
  have hBridge2 : q11EdgeS002G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge10 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16400625769558041923025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P07AtanP0 * (q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16400625769558041923025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16400625769558041923025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P07AtanP0 * (q11EdgeS002G004082P07AtanDown ^ 2)) = q11EdgeS002G004082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07AtanDown ^ 2) 0 q11EdgeS002G004082P07AtanP0 q11EdgeS002G004082P07AtanP1 q11EdgeS002G004082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e3e72f3ca6330e20 : q11EdgeS002G004082P07AtanP2 = N3.frac (268980525633091314847203669650303440025150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanP2_exact : (q11EdgeS002G004082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G004082P07AtanP2 = N3.frac (268980525633091314847203669650303440025150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3e72f3ca6330e20
  have hBridge2 : q11EdgeS002G004082P07AtanP1 = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b8f0994d6c3a14f
  have hBridge3 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge10 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16400625769558041923025 : Int) * (16400625769558041923025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (268980525633091314847203669650303440025150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P07AtanP1 * (q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (268980525633091314847203669650303440025150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (268980525633091314847203669650303440025150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (268980525633091314847203669650303440025150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P07AtanP1 * (q11EdgeS002G004082P07AtanDown ^ 2)) = q11EdgeS002G004082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07AtanDown ^ 2) 1 q11EdgeS002G004082P07AtanP1 q11EdgeS002G004082P07AtanP2 q11EdgeS002G004082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a394aed06d6940e3 : q11EdgeS002G004082P07AtanP3 = N3.frac (4411448940207344867193706384970889087001323509427863434140280640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanP3_exact : (q11EdgeS002G004082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G004082P07AtanP3 = N3.frac (4411448940207344867193706384970889087001323509427863434140280640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a394aed06d6940e3
  have hBridge2 : q11EdgeS002G004082P07AtanP2 = N3.frac (268980525633091314847203669650303440025150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3e72f3ca6330e20
  have hBridge3 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge10 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (268980525633091314847203669650303440025150625 : Int) * (16400625769558041923025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4411448940207344867193706384970889087001323509427863434140280640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P07AtanP2 * (q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (4411448940207344867193706384970889087001323509427863434140280640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4411448940207344867193706384970889087001323509427863434140280640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4411448940207344867193706384970889087001323509427863434140280640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P07AtanP2 * (q11EdgeS002G004082P07AtanDown ^ 2)) = q11EdgeS002G004082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07AtanDown ^ 2) 2 q11EdgeS002G004082P07AtanP2 q11EdgeS002G004082P07AtanP3 q11EdgeS002G004082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66fef00097e74248 : q11EdgeS002G004082P07AtanP4 = N3.frac (72350523169854093881886888623891537021361165190582336586495187663830925911932553937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanP4_exact : (q11EdgeS002G004082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G004082P07AtanP4 = N3.frac (72350523169854093881886888623891537021361165190582336586495187663830925911932553937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66fef00097e74248
  have hBridge2 : q11EdgeS002G004082P07AtanP3 = N3.frac (4411448940207344867193706384970889087001323509427863434140280640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a394aed06d6940e3
  have hBridge3 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge10 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4411448940207344867193706384970889087001323509427863434140280640625 : Int) * (16400625769558041923025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (72350523169854093881886888623891537021361165190582336586495187663830925911932553937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P07AtanP3 * (q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (72350523169854093881886888623891537021361165190582336586495187663830925911932553937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72350523169854093881886888623891537021361165190582336586495187663830925911932553937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (72350523169854093881886888623891537021361165190582336586495187663830925911932553937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P07AtanP3 * (q11EdgeS002G004082P07AtanDown ^ 2)) = q11EdgeS002G004082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07AtanDown ^ 2) 3 q11EdgeS002G004082P07AtanP3 q11EdgeS002G004082P07AtanP4 q11EdgeS002G004082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4d2d61ae85380ea1 : q11EdgeS002G004082P07AtanP5 = N3.frac (1186593854740515241170989545166745537676763858558953830662711729922241981539203335838112554072115645787119140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanP5_exact : (q11EdgeS002G004082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G004082P07AtanP5 = N3.frac (1186593854740515241170989545166745537676763858558953830662711729922241981539203335838112554072115645787119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d2d61ae85380ea1
  have hBridge2 : q11EdgeS002G004082P07AtanP4 = N3.frac (72350523169854093881886888623891537021361165190582336586495187663830925911932553937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66fef00097e74248
  have hBridge3 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge10 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72350523169854093881886888623891537021361165190582336586495187663830925911932553937890625 : Int) * (16400625769558041923025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1186593854740515241170989545166745537676763858558953830662711729922241981539203335838112554072115645787119140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P07AtanP4 * (q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (1186593854740515241170989545166745537676763858558953830662711729922241981539203335838112554072115645787119140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1186593854740515241170989545166745537676763858558953830662711729922241981539203335838112554072115645787119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1186593854740515241170989545166745537676763858558953830662711729922241981539203335838112554072115645787119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P07AtanP4 * (q11EdgeS002G004082P07AtanDown ^ 2)) = q11EdgeS002G004082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07AtanDown ^ 2) 4 q11EdgeS002G004082P07AtanP4 q11EdgeS002G004082P07AtanP5 q11EdgeS002G004082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9e2e95dccbc3d74a : q11EdgeS002G004082P07AtanP6 = N3.frac (19460881752056506189235225507253696925714314505335828295337190046176500072612512862574833545595140974405100175512743470634160400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanP6_exact : (q11EdgeS002G004082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G004082P07AtanP6 = N3.frac (19460881752056506189235225507253696925714314505335828295337190046176500072612512862574833545595140974405100175512743470634160400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9e2e95dccbc3d74a
  have hBridge2 : q11EdgeS002G004082P07AtanP5 = N3.frac (1186593854740515241170989545166745537676763858558953830662711729922241981539203335838112554072115645787119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d2d61ae85380ea1
  have hBridge3 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128064927945 : Int) * (128064927945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16400625769558041923025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P07AtanDown ^ 2) = (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanDown) := pow_two q11EdgeS002G004082P07AtanDown
  have hBridge10 : (q11EdgeS002G004082P07AtanDown ^ 2) = N3.frac (16400625769558041923025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1186593854740515241170989545166745537676763858558953830662711729922241981539203335838112554072115645787119140625 : Int) * (16400625769558041923025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19460881752056506189235225507253696925714314505335828295337190046176500072612512862574833545595140974405100175512743470634160400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P07AtanP5 * (q11EdgeS002G004082P07AtanDown ^ 2)) = N3.frac (19460881752056506189235225507253696925714314505335828295337190046176500072612512862574833545595140974405100175512743470634160400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19460881752056506189235225507253696925714314505335828295337190046176500072612512862574833545595140974405100175512743470634160400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19460881752056506189235225507253696925714314505335828295337190046176500072612512862574833545595140974405100175512743470634160400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P07AtanP5 * (q11EdgeS002G004082P07AtanDown ^ 2)) = q11EdgeS002G004082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P07AtanDown ^ 2) 5 q11EdgeS002G004082P07AtanP5 q11EdgeS002G004082P07AtanP6 q11EdgeS002G004082P07AtanP5_exact hBridge19
def q11EdgeS002G004082P07AtanSeries : QI := ⟨((398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Rat) / (1001 * 2 ^ 520)), ((398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G004082P07AtanShifted : QI := ⟨((398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Rat) / (1001 * 2 ^ 520)), ((398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G004082P07AtanPositive : QI := ⟨((476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923 : Rat) / (95462799072265625 * 2 ^ 520)), ((476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G004082P07AtanValue : QI := ⟨((799809175531 : Rat) / 549755813888), ((199952293883 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_be385ed1d1f9f059 : q11EdgeS002G004082P07AtanSeries.lo = N3.frac (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef10808a8ba3b410 : q11EdgeS002G004082P07AtanSeries.hi = N3.frac (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanSeries_exact : atser q11EdgeS002G004082P07AtanRatio = q11EdgeS002G004082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082P07AtanRatio q11EdgeS002G004082P07AtanDown q11EdgeS002G004082P07AtanUp q11EdgeS002G004082P07AtanH0 q11EdgeS002G004082P07AtanP6 q11EdgeS002G004082P07AtanSeries
    q11EdgeS002G004082P07AtanDown_exact q11EdgeS002G004082P07AtanUp_exact q11EdgeS002G004082P07AtanH0_exact q11EdgeS002G004082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P07AtanDown = N3.frac (128064927945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P07AtanUp = N3.frac (64032463973) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G004082P07AtanH0 = N3.frac (197941346792766077300403942979582105158628985872359034975864251597701359490466857873272362842684771010140191146638174307977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86d26c73984adc1c
  have hBridge7 : q11EdgeS002G004082P07AtanP6 = N3.frac (19460881752056506189235225507253696925714314505335828295337190046176500072612512862574833545595140974405100175512743470634160400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9e2e95dccbc3d74a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (128064927945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128064927945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (128064927945 : Int) * (197941346792766077300403942979582105158628985872359034975864251597701359490466857873272362842684771010140191146638174307977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (25349344314351844536716531077074070903351233870732082781353790194960975730775180067951181088808320569762428443542744721737424743717265 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanH0) = N3.frac (25349344314351844536716531077074070903351233870732082781353790194960975730775180067951181088808320569762428443542744721737424743717265) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (128064927945 : Int) * (19460881752056506189235225507253696925714314505335828295337190046176500072612512862574833545595140974405100175512743470634160400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2492256419323281820692855689242270771626471704780901168669249422742364704551408727651031745187010601029306243217546345996032975131597740478515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanP6) = N3.frac (2492256419323281820692855689242270771626471704780901168669249422742364704551408727651031745187010601029306243217546345996032975131597740478515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2492256419323281820692855689242270771626471704780901168669249422742364704551408727651031745187010601029306243217546345996032975131597740478515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2492256419323281820692855689242270771626471704780901168669249422742364704551408727651031745187010601029306243217546345996032975131597740478515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanP6) / (13 : Rat)) = N3.frac (2492256419323281820692855689242270771626471704780901168669249422742364704551408727651031745187010601029306243217546345996032975131597740478515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((25349344314351844536716531077074070903351233870732082781353790194960975730775180067951181088808320569762428443542744721737424743717265 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2492256419323281820692855689242270771626471704780901168669249422742364704551408727651031745187010601029306243217546345996032975131597740478515625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanH0) - ((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanP6) / (13 : Rat))) = N3.frac (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((25349344314351844536716531077074070903351233870732082781353790194960975730775180067951181088808320569762428443542744721737424743717265 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2492256419323281820692855689242270771626471704780901168669249422742364704551408727651031745187010601029306243217546345996032975131597740478515625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (398391199075168071662073094047305643027445232741639244700799171698868932037860716037658147652278862508823311201261499238871575492182539220995363146025958975445 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanH0) + ((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanP6) / (13 : Rat))) = N3.frac (398391199075168071662073094047305643027445232741639244700799171698868932037860716037658147652278862508823311201261499238871575492182539220995363146025958975445) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64032463973 : Int) * 1099511627776 - (128064927945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G004082P07AtanUp - q11EdgeS002G004082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((398391199075168071662073094047305643027445232741639244700799171698868932037860716037658147652278862508823311201261499238871575492182539220995363146025958975445 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanH0) + ((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P07AtanUp - q11EdgeS002G004082P07AtanDown)) = N3.frac (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082P07AtanSeries.lo = N3.frac (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be385ed1d1f9f059
  have hBridge52 : q11EdgeS002G004082P07AtanSeries.hi = N3.frac (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef10808a8ba3b410
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanH0) - ((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanP6) / (13 : Rat))) = q11EdgeS002G004082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanH0) + ((q11EdgeS002G004082P07AtanDown * q11EdgeS002G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P07AtanUp - q11EdgeS002G004082P07AtanDown)) = q11EdgeS002G004082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_18b739890eafada1 : q11EdgeS002G004082P07AtanShifted.lo = N3.frac (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1dfc6f239993a50f : q11EdgeS002G004082P07AtanShifted.hi = N3.frac (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanShifted_exact : atanS q11EdgeS002G004082P07AtanReduced = q11EdgeS002G004082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082P07AtanReduced q11EdgeS002G004082P07AtanRatio q11EdgeS002G004082P07AtanIndex q11EdgeS002G004082P07AtanSeries q11EdgeS002G004082P07AtanShifted
    q11EdgeS002G004082P07AtanIndex_exact q11EdgeS002G004082P07AtanRatio_exact q11EdgeS002G004082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P07AtanSeries.lo = N3.frac (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be385ed1d1f9f059
  have hBridge5 : q11EdgeS002G004082P07AtanSeries.hi = N3.frac (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef10808a8ba3b410
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082P07AtanSeries.lo) = N3.frac (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082P07AtanSeries.hi) = N3.frac (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082P07AtanShifted.lo = N3.frac (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18b739890eafada1
  have hBridge17 : q11EdgeS002G004082P07AtanShifted.hi = N3.frac (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dfc6f239993a50f
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082P07AtanSeries.lo) = q11EdgeS002G004082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082P07AtanSeries.hi) = q11EdgeS002G004082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7f197ec063799cb3 : q11EdgeS002G004082P07AtanPositive.lo = N3.frac (476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93983736d4092bbb : q11EdgeS002G004082P07AtanPositive.hi = N3.frac (476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P07AtanPositive_exact : atanP q11EdgeS002G004082P07AtanMagnitude = q11EdgeS002G004082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082P07AtanMagnitude q11EdgeS002G004082P07AtanReduced q11EdgeS002G004082P07AtanShifted q11EdgeS002G004082P07AtanPositive
    q11EdgeS002G004082P07AtanReduced_exact q11EdgeS002G004082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P07AtanMagnitude = N3.frac (31900714562351870267) (3715615741250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3715615741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3715615741249999999 rfl
  have hInt7 : (1 : Int) * 3715615741250000000 < (31900714562351870267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28185098821101870266 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082P07AtanShifted.lo = N3.frac (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18b739890eafada1
  have hBridge24 : q11EdgeS002G004082P07AtanShifted.hi = N3.frac (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dfc6f239993a50f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (398391199078292941960939402270918621854468192213693591441606807820878948154445713148216733038019288917989866664392485996924103521700882644650330719617555441621 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P07AtanShifted.hi) = N3.frac (476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (398391199074784264173497308646918943251301923042808768058262912918893867626758391873157230708220603620064511568702986077416073354899150142825097093992267569195 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P07AtanShifted.lo) = N3.frac (476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082P07AtanPositive.lo = N3.frac (476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f197ec063799cb3
  have hBridge46 : q11EdgeS002G004082P07AtanPositive.hi = N3.frac (476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93983736d4092bbb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P07AtanShifted.hi) = q11EdgeS002G004082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P07AtanShifted.lo) = q11EdgeS002G004082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082P07AtanValue_exact : atanI q11EdgeS002G004082P07AtanArgument = q11EdgeS002G004082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082P07AtanArgument q11EdgeS002G004082P07AtanMagnitude q11EdgeS002G004082P07AtanPositive q11EdgeS002G004082P07AtanValue
    q11EdgeS002G004082P07AtanMagnitude_exact q11EdgeS002G004082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P07AtanArgument = N3.frac (31900714562351870267) (3715615741250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3715615741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3715615741249999999 rfl
  have hInt7 : (0 : Int) * 3715615741250000000 ≤ (31900714562351870267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31900714562351870267 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P07AtanPositive.lo = N3.frac (476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f197ec063799cb3
  have hBridge10 : q11EdgeS002G004082P07AtanPositive.hi = N3.frac (476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93983736d4092bbb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1599618351062 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 273372877061700258102600376205604157239178764578807202687150919427779507357584112101878239539640737686139332760750878946543701879276489174375444636274948088901416527748661248 rfl
  have hInt13 : (476703631854796426349620993756473419486747955265889965923659189134790864274160003893507772902261316073556248124604937645342976124705210151093223499043128632077203182497124923 : Int) * 1099511627776 < ((1599618351062 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 54293522788703543085719912446838517897707104230103582740126546518643485662523810841937096702182268444664424320417884161478945500966638670262740975421589511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G004082P07AtanPositive.lo) = N3.frac (1599618351062) 1099511627776 := root129_rdn_cert (1599618351062 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1599618351064 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 313618010977149616637284618329868486792732488462643937502351653314925104942935227956025270069299336753104781642215672474612166889755568480723362231753957567319828135344603135 rfl
  have hInt17 : (476703631855131039940302188993487859013773986370987356089899943905126414803134247637563647168528264732343218320036150065171268416924268507288971961776834035745317511434513861 : Int) * 1099511627776 ≤ (1599618351064 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14048388873254184551035670322574188344153380346266847924925812631497888077172694987790066172523669377698975438953090633410480490487559363914823379942580032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G004082P07AtanPositive.hi) = N3.frac (1599618351064) 1099511627776 := root129_rup_cert (1599618351064 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082P07AtanValue.lo = N3.frac (799809175531) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G004082P07AtanValue.hi = N3.frac (199952293883) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1599618351062 : Int) * 549755813888 = (799809175531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082P07AtanPositive.lo) = q11EdgeS002G004082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1599618351064 : Int) * 137438953472 = (199952293883 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082P07AtanPositive.hi) = q11EdgeS002G004082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082P07 : EV := ⟨⟨((-816284856473 : Rat) / 1099511627776), ((-816284856471 : Rat) / 1099511627776)⟩, ⟨((270795152373 : Rat) / 1099511627776), ((135397576187 : Rat) / 549755813888)⟩, ⟨((799809175531 : Rat) / 549755813888), ((199952293883 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G004082P07AtU_exact : edge q11EdgeS002G004082P07U q11EdgeS002G004082Y = q11EdgeS002G004082P07 := by
  refine q11Edge082_exact q11EdgeS002G004082P07U q11EdgeS002G004082Y q11EdgeS002G004082P07LogArgument q11EdgeS002G004082P07AtanArgument q11EdgeS002G004082P07LogValue q11EdgeS002G004082P07AtanValue q11EdgeS002G004082P07
    q11EdgeS002G004082P07LogArgument_exact q11EdgeS002G004082P07AtanArgument_exact q11EdgeS002G004082P07LogValue_exact q11EdgeS002G004082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P07U = N3.frac (31900714562351870267) (25105305393387805625) := rfl
  have hBridge5 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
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
  have hInt17 : 0 < (25105305393387805625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25105305393387805624 rfl
  have hInt18 : (0 : Int) * 25105305393387805625 ≤ (31900714562351870267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31900714562351870267 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082P07LogValue.lo = N3.frac (270795152373) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G004082P07LogValue.hi = N3.frac (135397576187) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (270795152373 : Int) * (1099511627776 : Int) = (270795152373 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.lo) = N3.frac (270795152373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (135397576187 : Int) * (549755813888 : Int) = (135397576187 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.hi) = N3.frac (135397576187) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082P07AtanValue.lo = N3.frac (799809175531) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G004082P07AtanValue.hi = N3.frac (199952293883) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((270795152373 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828716475403 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.lo) - (1 : Rat)) = N3.frac (-828716475403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25105305393387805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27603575198897418189972439040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31900714562351870267 : Int) * (-828716475403 : Int) * (27603575198897418189972439040000 : Int) = (-26436647734949397605953352542601 : Int) * 25105305393387805625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.lo) - (1 : Rat))) = N3.frac (-26436647734949397605953352542601) (27603575198897418189972439040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (799809175531 : Int) * (172522344993108863687327744 : Int) = (37147294532489599091921875 : Int) * 40168488629420489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082P07AtanValue.lo) = N3.frac (37147294532489599091921875) (172522344993108863687327744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27603575198897418189972439040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2123351938376724476151726080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-26436647734949397605953352542601 : Int) * 172522344993108863687327744 + (37147294532489599091921875 : Int) * 27603575198897418189972439040000) * (2123351938376724476151726080000 : Int) = (-1576390816134697057788142503277 : Int) * 27603575198897418189972439040000 * 172522344993108863687327744 := rfl
  have hBridge57 : ((q11EdgeS002G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P07AtanValue.lo)) = N3.frac (-1576390816134697057788142503277) (2123351938376724476151726080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((135397576187 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414358237701 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.hi) - (1 : Rat)) = N3.frac (-414358237701) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25105305393387805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13801787599448709094986219520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31900714562351870267 : Int) * (-414358237701 : Int) * (13801787599448709094986219520000 : Int) = (-13218323867458748445695500336167 : Int) * 25105305393387805625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.hi) - (1 : Rat))) = N3.frac (-13218323867458748445695500336167) (13801787599448709094986219520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43130586248277215921831936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (199952293883 : Int) * (43130586248277215921831936 : Int) = (9286823633134011072171875 : Int) * 40168488629420489 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082P07AtanValue.hi) = N3.frac (9286823633134011072171875) (43130586248277215921831936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13801787599448709094986219520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43130586248277215921831936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1061675969188362238075863040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13218323867458748445695500336167 : Int) * 43130586248277215921831936 + (9286823633134011072171875 : Int) * 13801787599448709094986219520000) * (1061675969188362238075863040000 : Int) = (-788195408065835761738500025859 : Int) * 13801787599448709094986219520000 * 43130586248277215921831936 := rfl
  have hBridge77 : ((q11EdgeS002G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P07AtanValue.hi)) = N3.frac (-788195408065835761738500025859) (1061675969188362238075863040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2123351938376724476151726080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-816284856473 : Int) * 2123351938376724476151726080000 ≤ (-1576390816134697057788142503277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112993138099332654465231618048 rfl
  have hInt80 : (-1576390816134697057788142503277 : Int) * 1099511627776 < ((-816284856473 : Int)+1) * 2123351938376724476151726080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010358800277391821686494461951 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P07AtanValue.lo))) = N3.frac (-816284856473) 1099511627776 := root129_rdn_cert (-816284856473 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1061675969188362238075863040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-816284856471 : Int)-1) * 1061675969188362238075863040000 < (-788195408065835761738500025859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658125677529491973082412220415 rfl
  have hInt84 : (-788195408065835761738500025859 : Int) * 1099511627776 ≤ (-816284856471 : Int) * 1061675969188362238075863040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 403550291658870264993450819584 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P07AtanValue.hi))) = N3.frac (-816284856471) 1099511627776 := root129_rup_cert (-816284856471 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082P07.g.lo = N3.frac (-816284856473) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-816284856473 : Int) * 1099511627776 = (-816284856473 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P07AtanValue.lo))) = q11EdgeS002G004082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082P07.g.hi = N3.frac (-816284856471) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-816284856471 : Int) * 1099511627776 = (-816284856471 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P07AtanValue.hi))) = q11EdgeS002G004082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082P07.l.lo = N3.frac (270795152373) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (270795152373 : Int) * 1099511627776 = (270795152373 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.lo) = q11EdgeS002G004082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082P07.l.hi = N3.frac (135397576187) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (135397576187 : Int) * 549755813888 = (135397576187 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P07LogValue.hi) = q11EdgeS002G004082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082P07.a.lo = N3.frac (799809175531) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (799809175531 : Int) * 549755813888 = (799809175531 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G004082P07AtanValue.lo = q11EdgeS002G004082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082P07.a.hi = N3.frac (199952293883) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (199952293883 : Int) * 137438953472 = (199952293883 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G004082P07AtanValue.hi = q11EdgeS002G004082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082P07_exact : edge (q11EdgeS002G004082X - pinnedEdge 7) q11EdgeS002G004082Y = q11EdgeS002G004082P07 := by
  rw [q11EdgeS002G004082P07U_exact]
  exact q11EdgeS002G004082P07AtU_exact

end Li2Lean.P0.Q11Data
end
