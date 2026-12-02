/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082F01U : Rat := ((4883548263153961739981 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082F01LogArgument : Rat := ((23851706205976741517934669623383977053880361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082F01AtanArgument : Rat := ((4883548263153961739981 : Rat) / 51600071925000000000)
theorem q11EdgeS000G023082F01U_exact : q11EdgeS000G023082X + frequencyEdge 1 = q11EdgeS000G023082F01U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 2 + (3 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (4883548263153961739981 : Int) * 1250406181029753845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G023082X + frequencyEdge 1) = N3.frac (4883548263153961739981) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082F01U = N3.frac (4883548263153961739981) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4883548263153961739981 : Int) * 1250406181029753845000 = (4883548263153961739981 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X + frequencyEdge 1) = q11EdgeS000G023082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082F01LogArgument_exact : q11EdgeS000G023082F01U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082F01LogArgument := by
  have hBridge1 : q11EdgeS000G023082F01U = N3.frac (4883548263153961739981) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4883548263153961739981 : Int) * (4883548263153961739981 : Int) * (1563515617557413544393917181292284025000000 : Int) = (23849043638554076344729044623383977053880361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082F01U * q11EdgeS000G023082F01U) = N3.frac (23849043638554076344729044623383977053880361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01U ^ 2) = (q11EdgeS000G023082F01U * q11EdgeS000G023082F01U) := pow_two q11EdgeS000G023082F01U
  have hBridge8 : (q11EdgeS000G023082F01U ^ 2) = N3.frac (23849043638554076344729044623383977053880361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23849043638554076344729044623383977053880361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (23851706205976741517934669623383977053880361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082F01U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (23851706205976741517934669623383977053880361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082F01LogArgument = N3.frac (23851706205976741517934669623383977053880361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23851706205976741517934669623383977053880361 : Int) * 1563515617557413544393917181292284025000000 = (23851706205976741517934669623383977053880361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082F01U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082F01AtanArgument_exact : q11EdgeS000G023082F01U / q11EdgeS000G023082Y = q11EdgeS000G023082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G023082F01U = N3.frac (4883548263153961739981) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4883548263153961739981 : Int) * 250081236205950769 * (51600071925000000000 : Int) = (4883548263153961739981 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082F01U / q11EdgeS000G023082Y) = N3.frac (4883548263153961739981) (51600071925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082F01AtanArgument = N3.frac (4883548263153961739981) (51600071925000000000) := rfl
  have hInt10 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4883548263153961739981 : Int) * 51600071925000000000 = (4883548263153961739981 : Int) * 51600071925000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082F01U / q11EdgeS000G023082Y) = q11EdgeS000G023082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082F01LogK : Int := 4
def q11EdgeS000G023082F01LogDown : Rat := ((1048327724603 : Rat) / 1099511627776)
def q11EdgeS000G023082F01LogUp : Rat := ((262081931151 : Rat) / 274877906944)
def q11EdgeS000G023082F01LogY : Rat := ((-51183903173 : Rat) / 2147839352379)
theorem q11EdgeS000G023082F01LogK_exact : logRed q11EdgeS000G023082F01LogArgument = q11EdgeS000G023082F01LogK := by
  have hBridge1 : q11EdgeS000G023082F01LogArgument = N3.frac (23851706205976741517934669623383977053880361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (454724185546639397287929078560133798753241 : Int) * 23851706205976741517934669623383977053880361 + (-6936897563808457669075132388241586791957879 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082F01LogArgument.num = (23851706205976741517934669623383977053880361 : Int) ∧ q11EdgeS000G023082F01LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (454724185546639397287929078560133798753241) (-6936897563808457669075132388241586791957879) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23851706205976741517934669623383977053880361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23851706205976741517934669623383977053880361 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23851706205976741517934669623383977053880361 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25016249880918616710302674900676544400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23851706205976741517934669623383977053880361 : Int) * 1 * (25016249880918616710302674900676544400000000 : Int) = (23851706205976741517934669623383977053880361 : Int) * 1563515617557413544393917181292284025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082F01LogArgument / pow2z (4 : Int)) = N3.frac (23851706205976741517934669623383977053880361) (25016249880918616710302674900676544400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25016249880918616710302674900676544400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25016249880918616710302674900676544399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23851706205976741517934669623383977053880361 : Int) * 3 ≤ (4 : Int) * 25016249880918616710302674900676544400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28509880905744242287406690732554246438358917 rfl
  have hBridge42 : (q11EdgeS000G023082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25016249880918616710302674900676544400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25016249880918616710302674900676544399999999 rfl
  have hInt45 : (2 : Int) * 25016249880918616710302674900676544400000000 ≤ (23851706205976741517934669623383977053880361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21522618856092991133198659068798842361641083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G023082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G023082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23851706205976741517934669623383977053880361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G023082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G023082F01LogDown_exact : rdn (q11EdgeS000G023082F01LogArgument / pow2z q11EdgeS000G023082F01LogK) = q11EdgeS000G023082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F01LogArgument = N3.frac (23851706205976741517934669623383977053880361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25016249880918616710302674900676544400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23851706205976741517934669623383977053880361 : Int) * 1 * (25016249880918616710302674900676544400000000 : Int) = (23851706205976741517934669623383977053880361 : Int) * 1563515617557413544393917181292284025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F01LogArgument / pow2z q11EdgeS000G023082F01LogK) = N3.frac (23851706205976741517934669623383977053880361) (25016249880918616710302674900676544400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25016249880918616710302674900676544400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048327724603 : Int) * 25016249880918616710302674900676544400000000 ≤ (23851706205976741517934669623383977053880361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4925043046853289181016667843726707068507136 rfl
  have hInt18 : (23851706205976741517934669623383977053880361 : Int) * 1099511627776 < ((1048327724603 : Int)+1) * 25016249880918616710302674900676544400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20091206834065327529286007056949837331492863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082F01LogArgument / pow2z q11EdgeS000G023082F01LogK)) = N3.frac (1048327724603) 1099511627776 := root129_rdn_cert (1048327724603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F01LogDown = N3.frac (1048327724603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048327724603 : Int) * 1099511627776 = (1048327724603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082F01LogArgument / pow2z q11EdgeS000G023082F01LogK)) = q11EdgeS000G023082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F01LogUp_exact : rup (q11EdgeS000G023082F01LogArgument / pow2z q11EdgeS000G023082F01LogK) = q11EdgeS000G023082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F01LogArgument = N3.frac (23851706205976741517934669623383977053880361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25016249880918616710302674900676544400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23851706205976741517934669623383977053880361 : Int) * 1 * (25016249880918616710302674900676544400000000 : Int) = (23851706205976741517934669623383977053880361 : Int) * 1563515617557413544393917181292284025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F01LogArgument / pow2z q11EdgeS000G023082F01LogK) = N3.frac (23851706205976741517934669623383977053880361) (25016249880918616710302674900676544400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25016249880918616710302674900676544400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048327724604 : Int)-1) * 25016249880918616710302674900676544400000000 < (23851706205976741517934669623383977053880361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4925043046853289181016667843726707068507135 rfl
  have hInt18 : (23851706205976741517934669623383977053880361 : Int) * 1099511627776 ≤ (1048327724604 : Int) * 25016249880918616710302674900676544400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20091206834065327529286007056949837331492864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082F01LogArgument / pow2z q11EdgeS000G023082F01LogK)) = N3.frac (1048327724604) 1099511627776 := root129_rup_cert (1048327724604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F01LogUp = N3.frac (262081931151) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048327724604 : Int) * 274877906944 = (262081931151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082F01LogArgument / pow2z q11EdgeS000G023082F01LogK)) = q11EdgeS000G023082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F01LogY_exact : logCoordinate q11EdgeS000G023082F01LogDown = q11EdgeS000G023082F01LogY := by
  have hBridge1 : q11EdgeS000G023082F01LogDown = N3.frac (1048327724603) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048327724603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51183903173 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082F01LogDown - (1 : Rat)) = N3.frac (-51183903173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048327724603 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147839352379 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082F01LogDown + (1 : Rat)) = N3.frac (2147839352379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51183903173 : Int) * 1099511627776 * (2147839352379 : Int) = (-51183903173 : Int) * 1099511627776 * (2147839352379 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082F01LogDown - (1 : Rat)) / (q11EdgeS000G023082F01LogDown + (1 : Rat))) = N3.frac (-51183903173) (2147839352379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082F01LogDown = ((q11EdgeS000G023082F01LogDown - (1 : Rat)) / (q11EdgeS000G023082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082F01LogDown = N3.frac (-51183903173) (2147839352379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt23 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51183903173 : Int) * 2147839352379 = (-51183903173 : Int) * 2147839352379 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082F01LogDown = q11EdgeS000G023082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082F01LogH0 : Rat := ((114937797832958192775272384360364642218001870748389462804312464347097007704513592202506575750287235564856397748640971307139316 : Rat) / 114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055)
def q11EdgeS000G023082F01LogH1 : Rat := ((8306227266969299122903069985480751195711230051085803567181973367219022208146476746460480748613426109 : Rat) / 24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855)
def q11EdgeS000G023082F01LogH2 : Rat := ((1080387779996203390654373733690946679159299826196173935215246595805488420256 : Rat) / 5399747606696939125035100235254536942898709163254449385103367450394385644655)
def q11EdgeS000G023082F01LogH3 : Rat := ((33457516182950093879537577058566972490700768846785 : Rat) / 234099165697063455553574493460824492804811483337691)
def q11EdgeS000G023082F01LogH4 : Rat := ((5640992316378052313085268 : Rat) / 50745352719906263462556051)
def q11EdgeS000G023082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F01LogP1 : Rat := ((2619791944023039467929 : Rat) / 4613213883627842132959641)
def q11EdgeS000G023082F01LogP2 : Rat := ((6863309829968016360949411945034451419549041 : Rat) / 21281742336096677777597681223711317527710134848881)
def q11EdgeS000G023082F01LogP3 : Rat := ((17980443801884346046789804161182467895892972479006512653762206089 : Rat) / 98177229212671620455183640640991580779976530240989988820061226370807011721)
def q11EdgeS000G023082F01LogP4 : Rat := ((47105021822135601651410877223315658534074794202519469224106838977698434044379804019681 : Rat) / 452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161)
def q11EdgeS000G023082F01LogP5 : Rat := ((123405356692660324721525250720152251540012333031057741351187249791266465201177799264458111507270745684310649 : Rat) / 2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201)
def q11EdgeS000G023082F01LogP6 : Rat := ((323296359312721196391663248290347373907916535688763427597809554031483422859041533493972216491381879420265475639125246356108675921 : Rat) / 9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841)
theorem q11EdgeS000G023082F01LogH6_exact : hsum (q11EdgeS000G023082F01LogY ^ 2) 6 0 = q11EdgeS000G023082F01LogH6 := by
  have hBridge1 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt2 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge6 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge8 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082F01LogH5_exact : hsum (q11EdgeS000G023082F01LogY ^ 2) 5 1 = q11EdgeS000G023082F01LogH5 := by
  have hBridge1 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt2 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge6 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge8 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2619791944023039467929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4613213883627842132959641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH6)) = q11EdgeS000G023082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 5 0 q11EdgeS000G023082F01LogH6 q11EdgeS000G023082F01LogH5 q11EdgeS000G023082F01LogH6_exact hBridge32
theorem q11EdgeS000G023082F01LogH4_exact : hsum (q11EdgeS000G023082F01LogY ^ 2) 4 2 = q11EdgeS000G023082F01LogH4 := by
  have hBridge1 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt2 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge6 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge8 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F01LogH4 = N3.frac (5640992316378052313085268) (50745352719906263462556051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50745352719906263462556051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2619791944023039467929 : Int) * (1 : Int) * (50745352719906263462556051 : Int) = (2619791944023039467929 : Int) * 4613213883627842132959641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH5) = N3.frac (2619791944023039467929) (50745352719906263462556051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50745352719906263462556051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50745352719906263462556051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50745352719906263462556051 + (2619791944023039467929 : Int) * 9) * (50745352719906263462556051 : Int) = (5640992316378052313085268 : Int) * 9 * 50745352719906263462556051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH5)) = N3.frac (5640992316378052313085268) (50745352719906263462556051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50745352719906263462556051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50745352719906263462556051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5640992316378052313085268 : Int) * 50745352719906263462556051 = (5640992316378052313085268 : Int) * 50745352719906263462556051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH5)) = q11EdgeS000G023082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 4 1 q11EdgeS000G023082F01LogH5 q11EdgeS000G023082F01LogH4 q11EdgeS000G023082F01LogH5_exact hBridge32
theorem q11EdgeS000G023082F01LogH3_exact : hsum (q11EdgeS000G023082F01LogY ^ 2) 3 3 = q11EdgeS000G023082F01LogH3 := by
  have hBridge1 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt2 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge6 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge8 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F01LogH3 = N3.frac (33457516182950093879537577058566972490700768846785) (234099165697063455553574493460824492804811483337691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F01LogH4 = N3.frac (5640992316378052313085268) (50745352719906263462556051) := rfl
  have hInt19 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50745352719906263462556051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234099165697063455553574493460824492804811483337691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2619791944023039467929 : Int) * (5640992316378052313085268 : Int) * (234099165697063455553574493460824492804811483337691 : Int) = (14778226226743086169792278449187804299128369972 : Int) * 4613213883627842132959641 * 50745352719906263462556051 := rfl
  have hBridge23 : ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH4) = N3.frac (14778226226743086169792278449187804299128369972) (234099165697063455553574493460824492804811483337691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234099165697063455553574493460824492804811483337691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (234099165697063455553574493460824492804811483337691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234099165697063455553574493460824492804811483337691 + (14778226226743086169792278449187804299128369972 : Int) * 7) * (234099165697063455553574493460824492804811483337691 : Int) = (33457516182950093879537577058566972490700768846785 : Int) * 7 * 234099165697063455553574493460824492804811483337691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH4)) = N3.frac (33457516182950093879537577058566972490700768846785) (234099165697063455553574493460824492804811483337691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (234099165697063455553574493460824492804811483337691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (234099165697063455553574493460824492804811483337691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33457516182950093879537577058566972490700768846785 : Int) * 234099165697063455553574493460824492804811483337691 = (33457516182950093879537577058566972490700768846785 : Int) * 234099165697063455553574493460824492804811483337691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH4)) = q11EdgeS000G023082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 3 2 q11EdgeS000G023082F01LogH4 q11EdgeS000G023082F01LogH3 q11EdgeS000G023082F01LogH4_exact hBridge32
theorem q11EdgeS000G023082F01LogH2_exact : hsum (q11EdgeS000G023082F01LogY ^ 2) 2 4 = q11EdgeS000G023082F01LogH2 := by
  have hBridge1 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt2 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge6 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge8 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F01LogH2 = N3.frac (1080387779996203390654373733690946679159299826196173935215246595805488420256) (5399747606696939125035100235254536942898709163254449385103367450394385644655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F01LogH3 = N3.frac (33457516182950093879537577058566972490700768846785) (234099165697063455553574493460824492804811483337691) := rfl
  have hInt19 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (234099165697063455553574493460824492804811483337691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1079949521339387825007020047050907388579741832650889877020673490078877128931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2619791944023039467929 : Int) * (33457516182950093879537577058566972490700768846785 : Int) * (1079949521339387825007020047050907388579741832650889877020673490078877128931 : Int) = (87651731363113129470737328007858115911598709056811638914621145322258265 : Int) * 4613213883627842132959641 * 234099165697063455553574493460824492804811483337691 := rfl
  have hBridge23 : ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH3) = N3.frac (87651731363113129470737328007858115911598709056811638914621145322258265) (1079949521339387825007020047050907388579741832650889877020673490078877128931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1079949521339387825007020047050907388579741832650889877020673490078877128931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5399747606696939125035100235254536942898709163254449385103367450394385644655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1079949521339387825007020047050907388579741832650889877020673490078877128931 + (87651731363113129470737328007858115911598709056811638914621145322258265 : Int) * 5) * (5399747606696939125035100235254536942898709163254449385103367450394385644655 : Int) = (1080387779996203390654373733690946679159299826196173935215246595805488420256 : Int) * 5 * 1079949521339387825007020047050907388579741832650889877020673490078877128931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH3)) = N3.frac (1080387779996203390654373733690946679159299826196173935215246595805488420256) (5399747606696939125035100235254536942898709163254449385103367450394385644655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5399747606696939125035100235254536942898709163254449385103367450394385644655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5399747606696939125035100235254536942898709163254449385103367450394385644655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1080387779996203390654373733690946679159299826196173935215246595805488420256 : Int) * 5399747606696939125035100235254536942898709163254449385103367450394385644655 = (1080387779996203390654373733690946679159299826196173935215246595805488420256 : Int) * 5399747606696939125035100235254536942898709163254449385103367450394385644655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH3)) = q11EdgeS000G023082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 2 3 q11EdgeS000G023082F01LogH3 q11EdgeS000G023082F01LogH2 q11EdgeS000G023082F01LogH3_exact hBridge32
theorem q11EdgeS000G023082F01LogH1_exact : hsum (q11EdgeS000G023082F01LogY ^ 2) 1 5 = q11EdgeS000G023082F01LogH1 := by
  have hBridge1 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt2 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge6 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge8 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F01LogH1 = N3.frac (8306227266969299122903069985480751195711230051085803567181973367219022208146476746460480748613426109) (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F01LogH2 = N3.frac (1080387779996203390654373733690946679159299826196173935215246595805488420256) (5399747606696939125035100235254536942898709163254449385103367450394385644655) := rfl
  have hInt19 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5399747606696939125035100235254536942898709163254449385103367450394385644655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2619791944023039467929 : Int) * (1080387779996203390654373733690946679159299826196173935215246595805488420256 : Int) * (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 : Int) = (2830391202454989553029919231649485997756038930161476380127422961107540152027842194044668985969824 : Int) * 4613213883627842132959641 * 5399747606696939125035100235254536942898709163254449385103367450394385644655 := rfl
  have hBridge23 : ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH2) = N3.frac (2830391202454989553029919231649485997756038930161476380127422961107540152027842194044668985969824) (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 + (2830391202454989553029919231649485997756038930161476380127422961107540152027842194044668985969824 : Int) * 3) * (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 : Int) = (8306227266969299122903069985480751195711230051085803567181973367219022208146476746460480748613426109 : Int) * 3 * 24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH2)) = N3.frac (8306227266969299122903069985480751195711230051085803567181973367219022208146476746460480748613426109) (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8306227266969299122903069985480751195711230051085803567181973367219022208146476746460480748613426109 : Int) * 24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 = (8306227266969299122903069985480751195711230051085803567181973367219022208146476746460480748613426109 : Int) * 24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH2)) = q11EdgeS000G023082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 1 4 q11EdgeS000G023082F01LogH2 q11EdgeS000G023082F01LogH1 q11EdgeS000G023082F01LogH2_exact hBridge32
theorem q11EdgeS000G023082F01LogH0_exact : hsum (q11EdgeS000G023082F01LogY ^ 2) 0 6 = q11EdgeS000G023082F01LogH0 := by
  have hBridge1 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt2 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge6 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge8 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F01LogH0 = N3.frac (114937797832958192775272384360364642218001870748389462804312464347097007704513592202506575750287235564856397748640971307139316) (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F01LogH1 = N3.frac (8306227266969299122903069985480751195711230051085803567181973367219022208146476746460480748613426109) (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855) := rfl
  have hInt19 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2619791944023039467929 : Int) * (8306227266969299122903069985480751195711230051085803567181973367219022208146476746460480748613426109 : Int) * (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 : Int) = (21760587279230678194236053129000402059898774100985713925176929012376230936760205754443827493118963401071066838057116758261 : Int) * 4613213883627842132959641 * 24910190627300532400050120198747305129140422036466926272405537832773744003983346712799308238882368855 := rfl
  have hBridge23 : ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH1) = N3.frac (21760587279230678194236053129000402059898774100985713925176929012376230936760205754443827493118963401071066838057116758261) (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 + (21760587279230678194236053129000402059898774100985713925176929012376230936760205754443827493118963401071066838057116758261 : Int) * 1) * (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 : Int) = (114937797832958192775272384360364642218001870748389462804312464347097007704513592202506575750287235564856397748640971307139316 : Int) * 1 * 114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH1)) = N3.frac (114937797832958192775272384360364642218001870748389462804312464347097007704513592202506575750287235564856397748640971307139316) (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114937797832958192775272384360364642218001870748389462804312464347097007704513592202506575750287235564856397748640971307139316 : Int) * 114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 = (114937797832958192775272384360364642218001870748389462804312464347097007704513592202506575750287235564856397748640971307139316 : Int) * 114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F01LogY ^ 2) * q11EdgeS000G023082F01LogH1)) = q11EdgeS000G023082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 0 5 q11EdgeS000G023082F01LogH1 q11EdgeS000G023082F01LogH0 q11EdgeS000G023082F01LogH1_exact hBridge32
theorem q11EdgeS000G023082F01LogP0_exact : (q11EdgeS000G023082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F01LogP0 := by
  have hBridge1 : q11EdgeS000G023082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082F01LogP1_exact : (q11EdgeS000G023082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F01LogP1 := by
  have hBridge1 : q11EdgeS000G023082F01LogP1 = N3.frac (2619791944023039467929) (4613213883627842132959641) := rfl
  have hBridge2 : q11EdgeS000G023082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt4 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge8 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge10 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2619791944023039467929 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 1 * 4613213883627842132959641 := rfl
  have hBridge15 : (q11EdgeS000G023082F01LogP0 * (q11EdgeS000G023082F01LogY ^ 2)) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2619791944023039467929 : Int) * 4613213883627842132959641 = (2619791944023039467929 : Int) * 4613213883627842132959641 := rfl
  have hBridge19 : (q11EdgeS000G023082F01LogP0 * (q11EdgeS000G023082F01LogY ^ 2)) = q11EdgeS000G023082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 0 q11EdgeS000G023082F01LogP0 q11EdgeS000G023082F01LogP1 q11EdgeS000G023082F01LogP0_exact hBridge19
theorem q11EdgeS000G023082F01LogP2_exact : (q11EdgeS000G023082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F01LogP2 := by
  have hBridge1 : q11EdgeS000G023082F01LogP2 = N3.frac (6863309829968016360949411945034451419549041) (21281742336096677777597681223711317527710134848881) := rfl
  have hBridge2 : q11EdgeS000G023082F01LogP1 = N3.frac (2619791944023039467929) (4613213883627842132959641) := rfl
  have hBridge3 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt4 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge8 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge10 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge9.trans hBridge8
  have hInt11 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21281742336096677777597681223711317527710134848881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2619791944023039467929 : Int) * (2619791944023039467929 : Int) * (21281742336096677777597681223711317527710134848881 : Int) = (6863309829968016360949411945034451419549041 : Int) * 4613213883627842132959641 * 4613213883627842132959641 := rfl
  have hBridge15 : (q11EdgeS000G023082F01LogP1 * (q11EdgeS000G023082F01LogY ^ 2)) = N3.frac (6863309829968016360949411945034451419549041) (21281742336096677777597681223711317527710134848881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21281742336096677777597681223711317527710134848881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21281742336096677777597681223711317527710134848881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6863309829968016360949411945034451419549041 : Int) * 21281742336096677777597681223711317527710134848881 = (6863309829968016360949411945034451419549041 : Int) * 21281742336096677777597681223711317527710134848881 := rfl
  have hBridge19 : (q11EdgeS000G023082F01LogP1 * (q11EdgeS000G023082F01LogY ^ 2)) = q11EdgeS000G023082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 1 q11EdgeS000G023082F01LogP1 q11EdgeS000G023082F01LogP2 q11EdgeS000G023082F01LogP1_exact hBridge19
theorem q11EdgeS000G023082F01LogP3_exact : (q11EdgeS000G023082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F01LogP3 := by
  have hBridge1 : q11EdgeS000G023082F01LogP3 = N3.frac (17980443801884346046789804161182467895892972479006512653762206089) (98177229212671620455183640640991580779976530240989988820061226370807011721) := rfl
  have hBridge2 : q11EdgeS000G023082F01LogP2 = N3.frac (6863309829968016360949411945034451419549041) (21281742336096677777597681223711317527710134848881) := rfl
  have hBridge3 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt4 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge8 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge10 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge9.trans hBridge8
  have hInt11 : (21281742336096677777597681223711317527710134848881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98177229212671620455183640640991580779976530240989988820061226370807011721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6863309829968016360949411945034451419549041 : Int) * (2619791944023039467929 : Int) * (98177229212671620455183640640991580779976530240989988820061226370807011721 : Int) = (17980443801884346046789804161182467895892972479006512653762206089 : Int) * 21281742336096677777597681223711317527710134848881 * 4613213883627842132959641 := rfl
  have hBridge15 : (q11EdgeS000G023082F01LogP2 * (q11EdgeS000G023082F01LogY ^ 2)) = N3.frac (17980443801884346046789804161182467895892972479006512653762206089) (98177229212671620455183640640991580779976530240989988820061226370807011721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98177229212671620455183640640991580779976530240989988820061226370807011721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98177229212671620455183640640991580779976530240989988820061226370807011721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17980443801884346046789804161182467895892972479006512653762206089 : Int) * 98177229212671620455183640640991580779976530240989988820061226370807011721 = (17980443801884346046789804161182467895892972479006512653762206089 : Int) * 98177229212671620455183640640991580779976530240989988820061226370807011721 := rfl
  have hBridge19 : (q11EdgeS000G023082F01LogP2 * (q11EdgeS000G023082F01LogY ^ 2)) = q11EdgeS000G023082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 2 q11EdgeS000G023082F01LogP2 q11EdgeS000G023082F01LogP3 q11EdgeS000G023082F01LogP2_exact hBridge19
theorem q11EdgeS000G023082F01LogP4_exact : (q11EdgeS000G023082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F01LogP4 := by
  have hBridge1 : q11EdgeS000G023082F01LogP4 = N3.frac (47105021822135601651410877223315658534074794202519469224106838977698434044379804019681) (452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161) := rfl
  have hBridge2 : q11EdgeS000G023082F01LogP3 = N3.frac (17980443801884346046789804161182467895892972479006512653762206089) (98177229212671620455183640640991580779976530240989988820061226370807011721) := rfl
  have hBridge3 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt4 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge8 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge10 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge9.trans hBridge8
  have hInt11 : (98177229212671620455183640640991580779976530240989988820061226370807011721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17980443801884346046789804161182467895892972479006512653762206089 : Int) * (2619791944023039467929 : Int) * (452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161 : Int) = (47105021822135601651410877223315658534074794202519469224106838977698434044379804019681 : Int) * 98177229212671620455183640640991580779976530240989988820061226370807011721 * 4613213883627842132959641 := rfl
  have hBridge15 : (q11EdgeS000G023082F01LogP3 * (q11EdgeS000G023082F01LogY ^ 2)) = N3.frac (47105021822135601651410877223315658534074794202519469224106838977698434044379804019681) (452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47105021822135601651410877223315658534074794202519469224106838977698434044379804019681 : Int) * 452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161 = (47105021822135601651410877223315658534074794202519469224106838977698434044379804019681 : Int) * 452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161 := rfl
  have hBridge19 : (q11EdgeS000G023082F01LogP3 * (q11EdgeS000G023082F01LogY ^ 2)) = q11EdgeS000G023082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 3 q11EdgeS000G023082F01LogP3 q11EdgeS000G023082F01LogP4 q11EdgeS000G023082F01LogP3_exact hBridge19
theorem q11EdgeS000G023082F01LogP5_exact : (q11EdgeS000G023082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F01LogP5 := by
  have hBridge1 : q11EdgeS000G023082F01LogP5 = N3.frac (123405356692660324721525250720152251540012333031057741351187249791266465201177799264458111507270745684310649) (2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201) := rfl
  have hBridge2 : q11EdgeS000G023082F01LogP4 = N3.frac (47105021822135601651410877223315658534074794202519469224106838977698434044379804019681) (452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161) := rfl
  have hBridge3 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt4 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge8 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge10 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge9.trans hBridge8
  have hInt11 : (452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47105021822135601651410877223315658534074794202519469224106838977698434044379804019681 : Int) * (2619791944023039467929 : Int) * (2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201 : Int) = (123405356692660324721525250720152251540012333031057741351187249791266465201177799264458111507270745684310649 : Int) * 452912556860009680000911276340860093257098582481216841316464324232249890981515394778169240706952161 * 4613213883627842132959641 := rfl
  have hBridge15 : (q11EdgeS000G023082F01LogP4 * (q11EdgeS000G023082F01LogY ^ 2)) = N3.frac (123405356692660324721525250720152251540012333031057741351187249791266465201177799264458111507270745684310649) (2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123405356692660324721525250720152251540012333031057741351187249791266465201177799264458111507270745684310649 : Int) * 2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201 = (123405356692660324721525250720152251540012333031057741351187249791266465201177799264458111507270745684310649 : Int) * 2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201 := rfl
  have hBridge19 : (q11EdgeS000G023082F01LogP4 * (q11EdgeS000G023082F01LogY ^ 2)) = q11EdgeS000G023082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 4 q11EdgeS000G023082F01LogP4 q11EdgeS000G023082F01LogP5 q11EdgeS000G023082F01LogP4_exact hBridge19
theorem q11EdgeS000G023082F01LogP6_exact : (q11EdgeS000G023082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F01LogP6 := by
  have hBridge1 : q11EdgeS000G023082F01LogP6 = N3.frac (323296359312721196391663248290347373907916535688763427597809554031483422859041533493972216491381879420265475639125246356108675921) (9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841) := rfl
  have hBridge2 : q11EdgeS000G023082F01LogP5 = N3.frac (123405356692660324721525250720152251540012333031057741351187249791266465201177799264458111507270745684310649) (2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201) := rfl
  have hBridge3 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hInt4 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge8 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge10 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge9.trans hBridge8
  have hInt11 : (2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123405356692660324721525250720152251540012333031057741351187249791266465201177799264458111507270745684310649 : Int) * (2619791944023039467929 : Int) * (9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841 : Int) = (323296359312721196391663248290347373907916535688763427597809554031483422859041533493972216491381879420265475639125246356108675921 : Int) * 2089382495375981129037784514677011669380763126805245038007041589419720572246851490850038762232620301844642303305507530734201 * 4613213883627842132959641 := rfl
  have hBridge15 : (q11EdgeS000G023082F01LogP5 * (q11EdgeS000G023082F01LogY ^ 2)) = N3.frac (323296359312721196391663248290347373907916535688763427597809554031483422859041533493972216491381879420265475639125246356108675921) (9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (323296359312721196391663248290347373907916535688763427597809554031483422859041533493972216491381879420265475639125246356108675921 : Int) * 9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841 = (323296359312721196391663248290347373907916535688763427597809554031483422859041533493972216491381879420265475639125246356108675921 : Int) * 9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841 := rfl
  have hBridge19 : (q11EdgeS000G023082F01LogP5 * (q11EdgeS000G023082F01LogY ^ 2)) = q11EdgeS000G023082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01LogY ^ 2) 5 q11EdgeS000G023082F01LogP5 q11EdgeS000G023082F01LogP6 q11EdgeS000G023082F01LogP5_exact hBridge19
def q11EdgeS000G023082F01LogPositive : QI := ⟨((1498039989561 : Rat) / 549755813888), ((2996079979125 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082F01LogPositive_exact : logPos q11EdgeS000G023082F01LogArgument q11EdgeS000G023082F01LogK = q11EdgeS000G023082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082F01LogArgument q11EdgeS000G023082F01LogK q11EdgeS000G023082F01LogDown q11EdgeS000G023082F01LogUp q11EdgeS000G023082F01LogY q11EdgeS000G023082F01LogH0 q11EdgeS000G023082F01LogP6 q11EdgeS000G023082F01LogPositive
    q11EdgeS000G023082F01LogDown_exact q11EdgeS000G023082F01LogUp_exact q11EdgeS000G023082F01LogY_exact q11EdgeS000G023082F01LogH0_exact q11EdgeS000G023082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F01LogDown = N3.frac (1048327724603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082F01LogUp = N3.frac (262081931151) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G023082F01LogY = N3.frac (-51183903173) (2147839352379) := rfl
  have hBridge7 : q11EdgeS000G023082F01LogH0 = N3.frac (114937797832958192775272384360364642218001870748389462804312464347097007704513592202506575750287235564856397748640971307139316) (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055) := rfl
  have hBridge8 : q11EdgeS000G023082F01LogP6 = N3.frac (323296359312721196391663248290347373907916535688763427597809554031483422859041533493972216491381879420265475639125246356108675921) (9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048327724603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048327724602 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147839352379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147839352378 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51183903173 : Int) * 1 < (0 : Int) * 2147839352379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51183903172 rfl
  have hBridge16 : q11EdgeS000G023082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082F01LogY) = N3.frac (51183903173) (2147839352379) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51183903173) (2147839352379))
  have hInt18 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51183903173 : Int) * (114937797832958192775272384360364642218001870748389462804312464347097007704513592202506575750287235564856397748640971307139316 : Int) * (246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 : Int) = (-5882965115199981367166609869801743386258995709918427309869414221978827905985858698355504381098491692089451824016014667725289993765449668 : Int) * 2147839352379 * 114916037245678962097078148307235641815941971974288477090387287418084631473576831996752131922794116601455326681802914190381055 := rfl
  have hBridge22 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0) = N3.frac (-5882965115199981367166609869801743386258995709918427309869414221978827905985858698355504381098491692089451824016014667725289993765449668) (246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5882965115199981367166609869801743386258995709918427309869414221978827905985858698355504381098491692089451824016014667725289993765449668 : Int) * (246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 : Int) = (-11765930230399962734333219739603486772517991419836854619738828443957655811971717396711008762196983384178903648032029335450579987530899336 : Int) * 1 * 246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) = N3.frac (-11765930230399962734333219739603486772517991419836854619738828443957655811971717396711008762196983384178903648032029335450579987530899336) (246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20702525940262259128319364530108757987910866175412342576734890084686466587755510428136235026883950355443726004540438906673501403217968413469337311379156100749739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51183903173 : Int) * (323296359312721196391663248290347373907916535688763427597809554031483422859041533493972216491381879420265475639125246356108675921 : Int) * (20702525940262259128319364530108757987910866175412342576734890084686466587755510428136235026883950355443726004540438906673501403217968413469337311379156100749739 : Int) = (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333 : Int) * 2147839352379 * 9638768335877461811688515195562359139042691337054505443287563213284715033901941205464699628993867692230945840862361866711280116137099833457831381841 := rfl
  have hBridge32 : ((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) = N3.frac (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333) (20702525940262259128319364530108757987910866175412342576734890084686466587755510428136235026883950355443726004540438906673501403217968413469337311379156100749739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147839352379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51183903173 : Int) * (-51183903173 : Int) * (4613213883627842132959641 : Int) = (2619791944023039467929 : Int) * 2147839352379 * 2147839352379 := rfl
  have hBridge37 : (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) = N3.frac (2619791944023039467929) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082F01LogY ^ 2) = (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogY) := pow_two q11EdgeS000G023082F01LogY
  have hBridge39 : (q11EdgeS000G023082F01LogY ^ 2) = N3.frac (2619791944023039467929) (4613213883627842132959641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4613213883627842132959641 - (2619791944023039467929 : Int) * 1) * (4613213883627842132959641 : Int) = (4610594091683819093491712 : Int) * 1 * 4613213883627842132959641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2)) = N3.frac (4610594091683819093491712) (4613213883627842132959641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20702525940262259128319364530108757987910866175412342576734890084686466587755510428136235026883950355443726004540438906673501403217968413469337311379156100749739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4613213883627842132959641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20690769210128477534397494947689564282278262516729288170370156899382202848418448003075470567211026763001736756464165453271630191526524622275079665818421530984448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4610594091683819093491712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333 : Int) * 4613213883627842132959641 * (20690769210128477534397494947689564282278262516729288170370156899382202848418448003075470567211026763001736756464165453271630191526524622275079665818421530984448 : Int) = (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333 : Int) * 20702525940262259128319364530108757987910866175412342576734890084686466587755510428136235026883950355443726004540438906673501403217968413469337311379156100749739 * (4610594091683819093491712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))) = N3.frac (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333) (20690769210128477534397494947689564282278262516729288170370156899382202848418448003075470567211026763001736756464165453271630191526524622275079665818421530984448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20690769210128477534397494947689564282278262516729288170370156899382202848418448003075470567211026763001736756464165453271630191526524622275079665818421530984448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10345384605064238767198747473844782141139131258364644085185078449691101424209224001537735283605513381500868378232082726635815095763262311137539832909210765492224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333 : Int) * (10345384605064238767198747473844782141139131258364644085185078449691101424209224001537735283605513381500868378232082726635815095763262311137539832909210765492224 : Int) = (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333 : Int) * 1 * 20690769210128477534397494947689564282278262516729288170370156899382202848418448003075470567211026763001736756464165453271630191526524622275079665818421530984448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2)))) = N3.frac (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333) (10345384605064238767198747473844782141139131258364644085185078449691101424209224001537735283605513381500868378232082726635815095763262311137539832909210765492224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G023082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G023082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G023082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((262081931151 : Int) * 1099511627776 - (1048327724603 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G023082F01LogUp - q11EdgeS000G023082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048327724603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048327724603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048327724603 : Int) = (1 : Int) * 1099511627776 * (1048327724603 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082F01LogUp - q11EdgeS000G023082F01LogDown) / q11EdgeS000G023082F01LogDown) = N3.frac (1) (1048327724603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10345384605064238767198747473844782141139131258364644085185078449691101424209224001537735283605513381500868378232082726635815095763262311137539832909210765492224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (568996153278533132195931111061463017762652219210055424685179314733010578331507320084575440598303235982547760802764549964969830266979427112564690810006592102072320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11765930230399962734333219739603486772517991419836854619738828443957655811971717396711008762196983384178903648032029335450579987530899336 : Int) * 10345384605064238767198747473844782141139131258364644085185078449691101424209224001537735283605513381500868378232082726635815095763262311137539832909210765492224 - (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333 : Int) * 246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845) * (568996153278533132195931111061463017762652219210055424685179314733010578331507320084575440598303235982547760802764549964969830266979427112564690810006592102072320 : Int) = (-27123964201723052247798005518366697397128019017924949878003510020970948419374519225015129272065506851573046792971344499236815380714303589729011093120621444004931 : Int) * 246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 * 10345384605064238767198747473844782141139131258364644085185078449691101424209224001537735283605513381500868378232082726635815095763262311137539832909210765492224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))))) = N3.frac (-27123964201723052247798005518366697397128019017924949878003510020970948419374519225015129272065506851573046792971344499236815380714303589729011093120621444004931) (568996153278533132195931111061463017762652219210055424685179314733010578331507320084575440598303235982547760802764549964969830266979427112564690810006592102072320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (568996153278533132195931111061463017762652219210055424685179314733010578331507320084575440598303235982547760802764549964969830266979427112564690810006592102072320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54263701751569092959969626527925779129281255646710913151281291459370668252135021217782539424734424207930351333881812092301352526376669608360737877846392832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27123964201723052247798005518366697397128019017924949878003510020970948419374519225015129272065506851573046792971344499236815380714303589729011093120621444004931 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 568996153278533132195931111061463017762652219210055424685179314733010578331507320084575440598303235982547760802764549964969830266979427112564690810006592102072320) * (54263701751569092959969626527925779129281255646710913151281291459370668252135021217782539424734424207930351333881812092301352526376669608360737877846392832000000000000000000000 : Int) = (147864184701552947677939739005380643363539806784637974451778315883383968116040576663016139135251265635749914930323799828362744533001193711689480690676217811583917842278363673901 : Int) * 568996153278533132195931111061463017762652219210055424685179314733010578331507320084575440598303235982547760802764549964969830266979427112564690810006592102072320 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))))) + ((q11EdgeS000G023082F01LogK : Rat) * L2.lo)) = N3.frac (147864184701552947677939739005380643363539806784637974451778315883383968116040576663016139135251265635749914930323799828362744533001193711689480690676217811583917842278363673901) (54263701751569092959969626527925779129281255646710913151281291459370668252135021217782539424734424207930351333881812092301352526376669608360737877846392832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10345384605064238767198747473844782141139131258364644085185078449691101424209224001537735283605513381500868378232082726635815095763262311137539832909210765492224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11765930230399962734333219739603486772517991419836854619738828443957655811971717396711008762196983384178903648032029335450579987530899336 : Int) * 10345384605064238767198747473844782141139131258364644085185078449691101424209224001537735283605513381500868378232082726635815095763262311137539832909210765492224 + (16547569551245738543255608684915797776637626580859266142269880200441759309171796677940910308047083905213629479067776899910837545405700597333 : Int) * 246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845) * (189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440 : Int) = (-9041321400574350748659257622576555385789967354194737374191123699025476381241610800988845249352203072333182219695388423221105379338949376912939654375331459432767 : Int) * 246821187015720144866733217788365516037699216603099930673139609654353429876820143286602584460441687429421221309143450218782954282430779845 * 10345384605064238767198747473844782141139131258364644085185078449691101424209224001537735283605513381500868378232082726635815095763262311137539832909210765492224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))))) = N3.frac (-9041321400574350748659257622576555385789967354194737374191123699025476381241610800988845249352203072333182219695388423221105379338949376912939654375331459432767) (189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048327724603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9041321400574350748659257622576555385789967354194737374191123699025476381241610800988845249352203072333182219695388423221105379338949376912939654375331459432767 : Int) * 1048327724603 + (1 : Int) * 189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440) * (189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440 : Int) = (-9041321400393428905255751641121024471868623296052686107905020758957465392167237878049731124741644428244576378078421007117655877564054130651127883185050764116287 : Int) * 189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440 * 1048327724603 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))))) + ((q11EdgeS000G023082F01LogUp - q11EdgeS000G023082F01LogDown) / q11EdgeS000G023082F01LogDown)) = N3.frac (-9041321400393428905255751641121024471868623296052686107905020758957465392167237878049731124741644428244576378078421007117655877564054130651127883185050764116287) (189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18087900583856364319989875509308593043093751882236971050427097153123556084045007072594179808244808069310117111293937364100450842125556536120245959282130944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9041321400393428905255751641121024471868623296052686107905020758957465392167237878049731124741644428244576378078421007117655877564054130651127883185050764116287 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440) * (18087900583856364319989875509308593043093751882236971050427097153123556084045007072594179808244808069310117111293937364100450842125556536120245959282130944000000000000000000000 : Int) = (49288061567201569944309874626197112130037213578672352810313480700756424314310301462802444753965343284603711681395256732624911337076689286928831603104224031451559420175196362993 : Int) * 189665384426177710731977037020487672587550739736685141561726438244336859443835773361525146866101078660849253600921516654989943422326475704188230270002197367357440 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))))) + ((q11EdgeS000G023082F01LogUp - q11EdgeS000G023082F01LogDown) / q11EdgeS000G023082F01LogDown)) + ((q11EdgeS000G023082F01LogK : Rat) * L2.hi)) = N3.frac (49288061567201569944309874626197112130037213578672352810313480700756424314310301462802444753965343284603711681395256732624911337076689286928831603104224031451559420175196362993) (18087900583856364319989875509308593043093751882236971050427097153123556084045007072594179808244808069310117111293937364100450842125556536120245959282130944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54263701751569092959969626527925779129281255646710913151281291459370668252135021217782539424734424207930351333881812092301352526376669608360737877846392832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996079979122 : Int) * 54263701751569092959969626527925779129281255646710913151281291459370668252135021217782539424734424207930351333881812092301352526376669608360737877846392832000000000000000000000 ≤ (147864184701552947677939739005380643363539806784637974451778315883383968116040576663016139135251265635749914930323799828362744533001193711689480690676217811583917842278363673901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52035390176206010300664723505216930286250678077870371698953526373975900719655623564560530636902052247102347318947240316013213965464695558993769764187522082933275596596157874176 rfl
  have hInt115 : (147864184701552947677939739005380643363539806784637974451778315883383968116040576663016139135251265635749914930323799828362744533001193711689480690676217811583917842278363673901 : Int) * 1099511627776 < ((2996079979122 : Int)+1) * 54263701751569092959969626527925779129281255646710913151281291459370668252135021217782539424734424207930351333881812092301352526376669608360737877846392832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228311575363082659304903022708848843030577568840541452327765085394767532479397653222008787832371960828004014934571776288138560911974049366968113658870749066724403403842125823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))))) + ((q11EdgeS000G023082F01LogK : Rat) * L2.lo))) = N3.frac (2996079979122) 1099511627776 := root129_rdn_cert (2996079979122 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18087900583856364319989875509308593043093751882236971050427097153123556084045007072594179808244808069310117111293937364100450842125556536120245959282130944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996079979125 : Int)-1) * 18087900583856364319989875509308593043093751882236971050427097153123556084045007072594179808244808069310117111293937364100450842125556536120245959282130944000000000000000000000 < (49288061567201569944309874626197112130037213578672352810313480700756424314310301462802444753965343284603711681395256732624911337076689286928831603104224031451559420175196362993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140359321063247379817978501471513634028944250933736310713508638456232596787353734739542165215050014749582471997123362341612690072090155164706676926705114416888174868397293567 rfl
  have hInt119 : (49288061567201569944309874626197112130037213578672352810313480700756424314310301462802444753965343284603711681395256732624911337076689286928831603104224031451559420175196362993 : Int) * 1099511627776 ≤ (2996079979125 : Int) * 18087900583856364319989875509308593043093751882236971050427097153123556084045007072594179808244808069310117111293937364100450842125556536120245959282130944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17947541262793116940171897007837079409064807631303234739713588514667323487257653337854637643029758054560534639296814001758838152053466380955539282355425829583111825131602706432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))))) + ((q11EdgeS000G023082F01LogUp - q11EdgeS000G023082F01LogDown) / q11EdgeS000G023082F01LogDown)) + ((q11EdgeS000G023082F01LogK : Rat) * L2.hi))) = N3.frac (2996079979125) 1099511627776 := root129_rup_cert (2996079979125 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082F01LogPositive.lo = N3.frac (1498039989561) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G023082F01LogPositive.hi = N3.frac (2996079979125) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996079979122 : Int) * 549755813888 = (1498039989561 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))))) + ((q11EdgeS000G023082F01LogK : Rat) * L2.lo))) = q11EdgeS000G023082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996079979125 : Int) * 1099511627776 = (2996079979125 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082F01LogY * q11EdgeS000G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F01LogY) * q11EdgeS000G023082F01LogP6) / ((1 : Rat) - (q11EdgeS000G023082F01LogY ^ 2))))) + ((q11EdgeS000G023082F01LogUp - q11EdgeS000G023082F01LogDown) / q11EdgeS000G023082F01LogDown)) + ((q11EdgeS000G023082F01LogK : Rat) * L2.hi))) = q11EdgeS000G023082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082F01LogValue : QI := ⟨((1498039989561 : Rat) / 549755813888), ((2996079979125 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082F01LogValue_exact : logI q11EdgeS000G023082F01LogArgument = q11EdgeS000G023082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082F01LogArgument q11EdgeS000G023082F01LogK q11EdgeS000G023082F01LogPositive q11EdgeS000G023082F01LogValue q11EdgeS000G023082F01LogK_exact q11EdgeS000G023082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F01LogArgument = N3.frac (23851706205976741517934669623383977053880361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (23851706205976741517934669623383977053880361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23851706205976741517934669623383977053880360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F01LogPositive.lo = N3.frac (1498039989561) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G023082F01LogPositive.hi = N3.frac (2996079979125) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082F01LogValue.lo = N3.frac (1498039989561) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G023082F01LogValue.hi = N3.frac (2996079979125) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1498039989561 : Int) * 549755813888 = (1498039989561 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G023082F01LogPositive.lo = q11EdgeS000G023082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996079979125 : Int) * 1099511627776 = (2996079979125 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082F01LogPositive.hi = q11EdgeS000G023082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082F01AtanMagnitude : Rat := ((4883548263153961739981 : Rat) / 51600071925000000000)
def q11EdgeS000G023082F01AtanReduced : Rat := ((51600071925000000000 : Rat) / 4883548263153961739981)
def q11EdgeS000G023082F01AtanRatio : Rat := ((51600071925000000000 : Rat) / 4883548263153961739981)
def q11EdgeS000G023082F01AtanDown : Rat := ((11617552651 : Rat) / 1099511627776)
def q11EdgeS000G023082F01AtanUp : Rat := ((2904388163 : Rat) / 274877906944)
def q11EdgeS000G023082F01AtanIndex : Nat := 0
theorem q11EdgeS000G023082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082F01AtanArgument = q11EdgeS000G023082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082F01AtanArgument = N3.frac (4883548263153961739981) (51600071925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (0 : Int) * 51600071925000000000 ≤ (4883548263153961739981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883548263153961739981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082F01AtanMagnitude = N3.frac (4883548263153961739981) (51600071925000000000) := rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883548263153961739981 : Int) * 51600071925000000000 = (4883548263153961739981 : Int) * 51600071925000000000 := rfl
  have hBridge11 : q11EdgeS000G023082F01AtanArgument = q11EdgeS000G023082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082F01AtanMagnitude = q11EdgeS000G023082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G023082F01AtanMagnitude = N3.frac (4883548263153961739981) (51600071925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (1 : Int) * 51600071925000000000 < (4883548263153961739981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4831948191228961739980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51600071925000000000 * (4883548263153961739981 : Int) = (51600071925000000000 : Int) * 1 * (4883548263153961739981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082F01AtanMagnitude) = N3.frac (51600071925000000000) (4883548263153961739981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082F01AtanReduced = N3.frac (51600071925000000000) (4883548263153961739981) := rfl
  have hInt14 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51600071925000000000 : Int) * 4883548263153961739981 = (51600071925000000000 : Int) * 4883548263153961739981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082F01AtanMagnitude) = q11EdgeS000G023082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082F01AtanIndex_exact : atIdx q11EdgeS000G023082F01AtanReduced = q11EdgeS000G023082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G023082F01AtanReduced = N3.frac (51600071925000000000) (4883548263153961739981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4883548263153961739981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4883548263153961739980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51600071925000000000 : Int) * 8 < (1 : Int) * 4883548263153961739981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4470747687753961739980 rfl
  have hBridge13 : q11EdgeS000G023082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082F01AtanIndex]
theorem q11EdgeS000G023082F01AtanRatio_exact : (q11EdgeS000G023082F01AtanReduced - (q11EdgeS000G023082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082F01AtanReduced * ((q11EdgeS000G023082F01AtanIndex : Rat) / 4)) = q11EdgeS000G023082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G023082F01AtanReduced = N3.frac (51600071925000000000) (4883548263153961739981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51600071925000000000 : Int) * 1 - (0 : Int) * 4883548263153961739981) * (4883548263153961739981 : Int) = (51600071925000000000 : Int) * 4883548263153961739981 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082F01AtanReduced - ((q11EdgeS000G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (51600071925000000000) (4883548263153961739981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51600071925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4883548263153961739981 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082F01AtanReduced * ((q11EdgeS000G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082F01AtanReduced * ((q11EdgeS000G023082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51600071925000000000 : Int) * 1 * (4883548263153961739981 : Int) = (51600071925000000000 : Int) * 4883548263153961739981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F01AtanReduced - ((q11EdgeS000G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F01AtanReduced * ((q11EdgeS000G023082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51600071925000000000) (4883548263153961739981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082F01AtanRatio = N3.frac (51600071925000000000) (4883548263153961739981) := rfl
  have hInt35 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4883548263153961739981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51600071925000000000 : Int) * 4883548263153961739981 = (51600071925000000000 : Int) * 4883548263153961739981 := rfl
  have hBridge38 : ((q11EdgeS000G023082F01AtanReduced - ((q11EdgeS000G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F01AtanReduced * ((q11EdgeS000G023082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082F01AtanDown_exact : rdn q11EdgeS000G023082F01AtanRatio = q11EdgeS000G023082F01AtanDown := by
  have hBridge1 : q11EdgeS000G023082F01AtanRatio = N3.frac (51600071925000000000) (4883548263153961739981) := rfl
  have hInt2 : 0 < (4883548263153961739981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11617552651 : Int) * 4883548263153961739981 ≤ (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4724673955331160760369 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 < ((11617552651 : Int)+1) * 4883548263153961739981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158874307822800979611 rfl
  have hBridge5 : (rdn q11EdgeS000G023082F01AtanRatio) = N3.frac (11617552651) 1099511627776 := root129_rdn_cert (11617552651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11617552651 : Int) * 1099511627776 = (11617552651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082F01AtanRatio) = q11EdgeS000G023082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082F01AtanUp_exact : rup q11EdgeS000G023082F01AtanRatio = q11EdgeS000G023082F01AtanUp := by
  have hBridge1 : q11EdgeS000G023082F01AtanRatio = N3.frac (51600071925000000000) (4883548263153961739981) := rfl
  have hInt2 : 0 < (4883548263153961739981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11617552652 : Int)-1) * 4883548263153961739981 < (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4724673955331160760368 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 ≤ (11617552652 : Int) * 4883548263153961739981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158874307822800979612 rfl
  have hBridge5 : (rup q11EdgeS000G023082F01AtanRatio) = N3.frac (11617552652) 1099511627776 := root129_rup_cert (11617552652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F01AtanUp = N3.frac (2904388163) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11617552652 : Int) * 274877906944 = (2904388163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082F01AtanRatio) = q11EdgeS000G023082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082F01AtanH0 : Rat := ((8947162876201787755472725380699494086568407558969571206489779820059336847013380789551778497609462399560121910649247658867453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G023082F01AtanH1 : Rat := ((2466899782046345806357374814648158179215589328351809619685443962329225861445279339624466756678301787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G023082F01AtanH2 : Rat := ((1224327383012724946119758558382024141095343174678984854363575877904728158093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G023082F01AtanH3 : Rat := ((144676099482068835282497074155938322408180376856335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G023082F01AtanH4 : Rat := ((13296969307994532107617727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G023082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F01AtanP1 : Rat := ((134967529598757127801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G023082F01AtanP2 : Rat := ((18216234045991381379386445550503047095601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G023082F01AtanP3 : Rat := ((2458600107780229076800988944366262618913574509589689821903401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G023082F01AtanP4 : Rat := ((331831182818335532495499698336618918244932201982271331550881918431492601633551201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G023082F01AtanP5 : Rat := ((44786434988824288652931921701246166944467396823891304509841451503147960592807042233438526826634039001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G023082F01AtanP6 : Rat := ((6044714489976954033023602684935144148641821292512904324240324195684961602518248658525717047090764114066682789778575366801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G023082F01AtanH6_exact : hsum (-q11EdgeS000G023082F01AtanDown ^ 2) 6 0 = q11EdgeS000G023082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge8 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (-134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082F01AtanH5_exact : hsum (-q11EdgeS000G023082F01AtanDown ^ 2) 5 1 = q11EdgeS000G023082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge8 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (-134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-134967529598757127801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH6)) = q11EdgeS000G023082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F01AtanDown ^ 2) 5 0 q11EdgeS000G023082F01AtanH6 q11EdgeS000G023082F01AtanH5 q11EdgeS000G023082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1984e7bd56a6faae : q11EdgeS000G023082F01AtanH4 = N3.frac (13296969307994532107617727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanH4_exact : hsum (-q11EdgeS000G023082F01AtanDown ^ 2) 4 2 = q11EdgeS000G023082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge8 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (-134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F01AtanH4 = N3.frac (13296969307994532107617727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1984e7bd56a6faae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-134967529598757127801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-134967529598757127801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH5) = N3.frac (-134967529598757127801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-134967529598757127801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296969307994532107617727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH5)) = N3.frac (13296969307994532107617727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296969307994532107617727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296969307994532107617727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH5)) = q11EdgeS000G023082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F01AtanDown ^ 2) 4 1 q11EdgeS000G023082F01AtanH5 q11EdgeS000G023082F01AtanH4 q11EdgeS000G023082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ccf0250e99314c85 : q11EdgeS000G023082F01AtanH3 = N3.frac (144676099482068835282497074155938322408180376856335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanH3_exact : hsum (-q11EdgeS000G023082F01AtanDown ^ 2) 3 3 = q11EdgeS000G023082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge8 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (-134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F01AtanH3 = N3.frac (144676099482068835282497074155938322408180376856335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccf0250e99314c85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F01AtanH4 = N3.frac (13296969307994532107617727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1984e7bd56a6faae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-134967529598757127801 : Int) * (13296969307994532107617727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1794659098650517095389183281956648250992128327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH4) = N3.frac (-1794659098650517095389183281956648250992128327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1794659098650517095389183281956648250992128327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144676099482068835282497074155938322408180376856335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH4)) = N3.frac (144676099482068835282497074155938322408180376856335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144676099482068835282497074155938322408180376856335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144676099482068835282497074155938322408180376856335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH4)) = q11EdgeS000G023082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F01AtanDown ^ 2) 3 2 q11EdgeS000G023082F01AtanH4 q11EdgeS000G023082F01AtanH3 q11EdgeS000G023082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6f4d434cbc3f2df8 : q11EdgeS000G023082F01AtanH2 = N3.frac (1224327383012724946119758558382024141095343174678984854363575877904728158093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanH2_exact : hsum (-q11EdgeS000G023082F01AtanDown ^ 2) 2 4 = q11EdgeS000G023082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge8 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (-134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F01AtanH2 = N3.frac (1224327383012724946119758558382024141095343174678984854363575877904728158093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f4d434cbc3f2df8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F01AtanH3 = N3.frac (144676099482068835282497074155938322408180376856335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccf0250e99314c85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-134967529598757127801 : Int) * (144676099482068835282497074155938322408180376856335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-19526575739078856293321926563678074620633171163816722939443918211469335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH3) = N3.frac (-19526575739078856293321926563678074620633171163816722939443918211469335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-19526575739078856293321926563678074620633171163816722939443918211469335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224327383012724946119758558382024141095343174678984854363575877904728158093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH3)) = N3.frac (1224327383012724946119758558382024141095343174678984854363575877904728158093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224327383012724946119758558382024141095343174678984854363575877904728158093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224327383012724946119758558382024141095343174678984854363575877904728158093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH3)) = q11EdgeS000G023082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F01AtanDown ^ 2) 2 3 q11EdgeS000G023082F01AtanH3 q11EdgeS000G023082F01AtanH2 q11EdgeS000G023082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d69d5eb1d6c74c8 : q11EdgeS000G023082F01AtanH1 = N3.frac (2466899782046345806357374814648158179215589328351809619685443962329225861445279339624466756678301787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanH1_exact : hsum (-q11EdgeS000G023082F01AtanDown ^ 2) 1 5 = q11EdgeS000G023082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge8 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (-134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F01AtanH1 = N3.frac (2466899782046345806357374814648158179215589328351809619685443962329225861445279339624466756678301787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d69d5eb1d6c74c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F01AtanH2 = N3.frac (1224327383012724946119758558382024141095343174678984854363575877904728158093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f4d434cbc3f2df8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-134967529598757127801 : Int) * (1224327383012724946119758558382024141095343174678984854363575877904728158093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-165244442305338808875255977674513150534394970124329603389094705437921831360495652054453733443493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH2) = N3.frac (-165244442305338808875255977674513150534394970124329603389094705437921831360495652054453733443493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-165244442305338808875255977674513150534394970124329603389094705437921831360495652054453733443493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466899782046345806357374814648158179215589328351809619685443962329225861445279339624466756678301787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH2)) = N3.frac (2466899782046345806357374814648158179215589328351809619685443962329225861445279339624466756678301787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466899782046345806357374814648158179215589328351809619685443962329225861445279339624466756678301787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466899782046345806357374814648158179215589328351809619685443962329225861445279339624466756678301787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH2)) = q11EdgeS000G023082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F01AtanDown ^ 2) 1 4 q11EdgeS000G023082F01AtanH2 q11EdgeS000G023082F01AtanH1 q11EdgeS000G023082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b921971cf314cbd : q11EdgeS000G023082F01AtanH0 = N3.frac (8947162876201787755472725380699494086568407558969571206489779820059336847013380789551778497609462399560121910649247658867453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanH0_exact : hsum (-q11EdgeS000G023082F01AtanDown ^ 2) 0 6 = q11EdgeS000G023082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge8 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (-134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F01AtanH0 = N3.frac (8947162876201787755472725380699494086568407558969571206489779820059336847013380789551778497609462399560121910649247658867453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b921971cf314cbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F01AtanH1 = N3.frac (2466899782046345806357374814648158179215589328351809619685443962329225861445279339624466756678301787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d69d5eb1d6c74c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-134967529598757127801 : Int) * (2466899782046345806357374814648158179215589328351809619685443962329225861445279339624466756678301787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-332951369350507685034550290942057984023013183688265468454850354007163274973949839942651506215186365282580236322405680387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH1) = N3.frac (-332951369350507685034550290942057984023013183688265468454850354007163274973949839942651506215186365282580236322405680387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-332951369350507685034550290942057984023013183688265468454850354007163274973949839942651506215186365282580236322405680387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947162876201787755472725380699494086568407558969571206489779820059336847013380789551778497609462399560121910649247658867453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH1)) = N3.frac (8947162876201787755472725380699494086568407558969571206489779820059336847013380789551778497609462399560121910649247658867453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947162876201787755472725380699494086568407558969571206489779820059336847013380789551778497609462399560121910649247658867453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947162876201787755472725380699494086568407558969571206489779820059336847013380789551778497609462399560121910649247658867453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F01AtanDown ^ 2)) * q11EdgeS000G023082F01AtanH1)) = q11EdgeS000G023082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F01AtanDown ^ 2) 0 5 q11EdgeS000G023082F01AtanH1 q11EdgeS000G023082F01AtanH0 q11EdgeS000G023082F01AtanH1_exact hBridge33
theorem q11EdgeS000G023082F01AtanP0_exact : (q11EdgeS000G023082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G023082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bbb58692f1aba6d3 : q11EdgeS000G023082F01AtanP1 = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanP1_exact : (q11EdgeS000G023082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G023082F01AtanP1 = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbb58692f1aba6d3
  have hBridge2 : q11EdgeS000G023082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge10 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (134967529598757127801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F01AtanP0 * (q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134967529598757127801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (134967529598757127801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F01AtanP0 * (q11EdgeS000G023082F01AtanDown ^ 2)) = q11EdgeS000G023082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01AtanDown ^ 2) 0 q11EdgeS000G023082F01AtanP0 q11EdgeS000G023082F01AtanP1 q11EdgeS000G023082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_406caa4f146a8df3 : q11EdgeS000G023082F01AtanP2 = N3.frac (18216234045991381379386445550503047095601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanP2_exact : (q11EdgeS000G023082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G023082F01AtanP2 = N3.frac (18216234045991381379386445550503047095601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_406caa4f146a8df3
  have hBridge2 : q11EdgeS000G023082F01AtanP1 = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbb58692f1aba6d3
  have hBridge3 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge10 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134967529598757127801 : Int) * (134967529598757127801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18216234045991381379386445550503047095601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F01AtanP1 * (q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (18216234045991381379386445550503047095601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18216234045991381379386445550503047095601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18216234045991381379386445550503047095601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F01AtanP1 * (q11EdgeS000G023082F01AtanDown ^ 2)) = q11EdgeS000G023082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01AtanDown ^ 2) 1 q11EdgeS000G023082F01AtanP1 q11EdgeS000G023082F01AtanP2 q11EdgeS000G023082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf0a7960a87a7e7b : q11EdgeS000G023082F01AtanP3 = N3.frac (2458600107780229076800988944366262618913574509589689821903401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanP3_exact : (q11EdgeS000G023082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G023082F01AtanP3 = N3.frac (2458600107780229076800988944366262618913574509589689821903401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf0a7960a87a7e7b
  have hBridge2 : q11EdgeS000G023082F01AtanP2 = N3.frac (18216234045991381379386445550503047095601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_406caa4f146a8df3
  have hBridge3 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge10 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18216234045991381379386445550503047095601 : Int) * (134967529598757127801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2458600107780229076800988944366262618913574509589689821903401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F01AtanP2 * (q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (2458600107780229076800988944366262618913574509589689821903401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2458600107780229076800988944366262618913574509589689821903401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2458600107780229076800988944366262618913574509589689821903401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F01AtanP2 * (q11EdgeS000G023082F01AtanDown ^ 2)) = q11EdgeS000G023082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01AtanDown ^ 2) 2 q11EdgeS000G023082F01AtanP2 q11EdgeS000G023082F01AtanP3 q11EdgeS000G023082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ae710e4991502b41 : q11EdgeS000G023082F01AtanP4 = N3.frac (331831182818335532495499698336618918244932201982271331550881918431492601633551201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanP4_exact : (q11EdgeS000G023082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G023082F01AtanP4 = N3.frac (331831182818335532495499698336618918244932201982271331550881918431492601633551201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae710e4991502b41
  have hBridge2 : q11EdgeS000G023082F01AtanP3 = N3.frac (2458600107780229076800988944366262618913574509589689821903401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf0a7960a87a7e7b
  have hBridge3 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge10 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2458600107780229076800988944366262618913574509589689821903401 : Int) * (134967529598757127801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (331831182818335532495499698336618918244932201982271331550881918431492601633551201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F01AtanP3 * (q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (331831182818335532495499698336618918244932201982271331550881918431492601633551201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (331831182818335532495499698336618918244932201982271331550881918431492601633551201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (331831182818335532495499698336618918244932201982271331550881918431492601633551201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F01AtanP3 * (q11EdgeS000G023082F01AtanDown ^ 2)) = q11EdgeS000G023082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01AtanDown ^ 2) 3 q11EdgeS000G023082F01AtanP3 q11EdgeS000G023082F01AtanP4 q11EdgeS000G023082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_17ab20f6310d6908 : q11EdgeS000G023082F01AtanP5 = N3.frac (44786434988824288652931921701246166944467396823891304509841451503147960592807042233438526826634039001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanP5_exact : (q11EdgeS000G023082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G023082F01AtanP5 = N3.frac (44786434988824288652931921701246166944467396823891304509841451503147960592807042233438526826634039001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_17ab20f6310d6908
  have hBridge2 : q11EdgeS000G023082F01AtanP4 = N3.frac (331831182818335532495499698336618918244932201982271331550881918431492601633551201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae710e4991502b41
  have hBridge3 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge10 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (331831182818335532495499698336618918244932201982271331550881918431492601633551201 : Int) * (134967529598757127801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44786434988824288652931921701246166944467396823891304509841451503147960592807042233438526826634039001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F01AtanP4 * (q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (44786434988824288652931921701246166944467396823891304509841451503147960592807042233438526826634039001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44786434988824288652931921701246166944467396823891304509841451503147960592807042233438526826634039001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44786434988824288652931921701246166944467396823891304509841451503147960592807042233438526826634039001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F01AtanP4 * (q11EdgeS000G023082F01AtanDown ^ 2)) = q11EdgeS000G023082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01AtanDown ^ 2) 4 q11EdgeS000G023082F01AtanP4 q11EdgeS000G023082F01AtanP5 q11EdgeS000G023082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_09f54b40f6a12b07 : q11EdgeS000G023082F01AtanP6 = N3.frac (6044714489976954033023602684935144148641821292512904324240324195684961602518248658525717047090764114066682789778575366801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanP6_exact : (q11EdgeS000G023082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G023082F01AtanP6 = N3.frac (6044714489976954033023602684935144148641821292512904324240324195684961602518248658525717047090764114066682789778575366801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_09f54b40f6a12b07
  have hBridge2 : q11EdgeS000G023082F01AtanP5 = N3.frac (44786434988824288652931921701246166944467396823891304509841451503147960592807042233438526826634039001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_17ab20f6310d6908
  have hBridge3 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11617552651 : Int) * (11617552651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134967529598757127801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F01AtanDown ^ 2) = (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanDown) := pow_two q11EdgeS000G023082F01AtanDown
  have hBridge10 : (q11EdgeS000G023082F01AtanDown ^ 2) = N3.frac (134967529598757127801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44786434988824288652931921701246166944467396823891304509841451503147960592807042233438526826634039001 : Int) * (134967529598757127801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6044714489976954033023602684935144148641821292512904324240324195684961602518248658525717047090764114066682789778575366801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F01AtanP5 * (q11EdgeS000G023082F01AtanDown ^ 2)) = N3.frac (6044714489976954033023602684935144148641821292512904324240324195684961602518248658525717047090764114066682789778575366801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6044714489976954033023602684935144148641821292512904324240324195684961602518248658525717047090764114066682789778575366801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6044714489976954033023602684935144148641821292512904324240324195684961602518248658525717047090764114066682789778575366801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F01AtanP5 * (q11EdgeS000G023082F01AtanDown ^ 2)) = q11EdgeS000G023082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F01AtanDown ^ 2) 5 q11EdgeS000G023082F01AtanP5 q11EdgeS000G023082F01AtanP6 q11EdgeS000G023082F01AtanP5_exact hBridge19
def q11EdgeS000G023082F01AtanSeries : QI := ⟨((1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Rat) / (45045 * 2 ^ 520)), ((1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G023082F01AtanShifted : QI := ⟨((1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Rat) / (45045 * 2 ^ 520)), ((1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G023082F01AtanPositive : QI := ⟨((4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G023082F01AtanValue : QI := ⟨((1715491705835 : Rat) / 1099511627776), ((1715491705837 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_354e185b05cf3e3d : q11EdgeS000G023082F01AtanSeries.lo = N3.frac (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d70512d24b723552 : q11EdgeS000G023082F01AtanSeries.hi = N3.frac (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanSeries_exact : atser q11EdgeS000G023082F01AtanRatio = q11EdgeS000G023082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082F01AtanRatio q11EdgeS000G023082F01AtanDown q11EdgeS000G023082F01AtanUp q11EdgeS000G023082F01AtanH0 q11EdgeS000G023082F01AtanP6 q11EdgeS000G023082F01AtanSeries
    q11EdgeS000G023082F01AtanDown_exact q11EdgeS000G023082F01AtanUp_exact q11EdgeS000G023082F01AtanH0_exact q11EdgeS000G023082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F01AtanDown = N3.frac (11617552651) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082F01AtanUp = N3.frac (2904388163) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G023082F01AtanH0 = N3.frac (8947162876201787755472725380699494086568407558969571206489779820059336847013380789551778497609462399560121910649247658867453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b921971cf314cbd
  have hBridge7 : q11EdgeS000G023082F01AtanP6 = N3.frac (6044714489976954033023602684935144148641821292512904324240324195684961602518248658525717047090764114066682789778575366801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_09f54b40f6a12b07
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11617552651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11617552651 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11617552651 : Int) * (8947162876201787755472725380699494086568407558969571206489779820059336847013380789551778497609462399560121910649247658867453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (103944135791346864149531500504740391759771626729555380798288609952936651764322283424129737386667607062694515536946352270431122257767903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanH0) = N3.frac (103944135791346864149531500504740391759771626729555380798288609952936651764322283424129737386667607062694515536946352270431122257767903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11617552651 : Int) * (6044714489976954033023602684935144148641821292512904324240324195684961602518248658525717047090764114066682789778575366801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (70224788847569875255258496917939001667120929006301538083787541920679268426169087978732637832105198470991057035168163955582254939451 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanP6) = N3.frac (70224788847569875255258496917939001667120929006301538083787541920679268426169087978732637832105198470991057035168163955582254939451) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (70224788847569875255258496917939001667120929006301538083787541920679268426169087978732637832105198470991057035168163955582254939451 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (70224788847569875255258496917939001667120929006301538083787541920679268426169087978732637832105198470991057035168163955582254939451 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanP6) / (13 : Rat)) = N3.frac (70224788847569875255258496917939001667120929006301538083787541920679268426169087978732637832105198470991057035168163955582254939451) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((103944135791346864149531500504740391759771626729555380798288609952936651764322283424129737386667607062694515536946352270431122257767903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (70224788847569875255258496917939001667120929006301538083787541920679268426169087978732637832105198470991057035168163955582254939451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanH0) - ((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanP6) / (13 : Rat))) = N3.frac (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((103944135791346864149531500504740391759771626729555380798288609952936651764322283424129737386667607062694515536946352270431122257767903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (70224788847569875255258496917939001667120929006301538083787541920679268426169087978732637832105198470991057035168163955582254939451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1633589744223948150276472419062781829345227156369907313083232520929265582310464486828521457327436296528980544172116751044042850812695636313541650541860537893779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanH0) + ((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanP6) / (13 : Rat))) = N3.frac (1633589744223948150276472419062781829345227156369907313083232520929265582310464486828521457327436296528980544172116751044042850812695636313541650541860537893779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2904388163 : Int) * 1099511627776 - (11617552651 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G023082F01AtanUp - q11EdgeS000G023082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1633589744223948150276472419062781829345227156369907313083232520929265582310464486828521457327436296528980544172116751044042850812695636313541650541860537893779 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanH0) + ((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F01AtanUp - q11EdgeS000G023082F01AtanDown)) = N3.frac (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082F01AtanSeries.lo = N3.frac (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_354e185b05cf3e3d
  have hBridge52 : q11EdgeS000G023082F01AtanSeries.hi = N3.frac (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d70512d24b723552
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanH0) - ((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanP6) / (13 : Rat))) = q11EdgeS000G023082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanH0) + ((q11EdgeS000G023082F01AtanDown * q11EdgeS000G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F01AtanUp - q11EdgeS000G023082F01AtanDown)) = q11EdgeS000G023082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5cc1d611d52f981b : q11EdgeS000G023082F01AtanShifted.lo = N3.frac (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f842055f37a9978 : q11EdgeS000G023082F01AtanShifted.hi = N3.frac (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanShifted_exact : atanS q11EdgeS000G023082F01AtanReduced = q11EdgeS000G023082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082F01AtanReduced q11EdgeS000G023082F01AtanRatio q11EdgeS000G023082F01AtanIndex q11EdgeS000G023082F01AtanSeries q11EdgeS000G023082F01AtanShifted
    q11EdgeS000G023082F01AtanIndex_exact q11EdgeS000G023082F01AtanRatio_exact q11EdgeS000G023082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F01AtanSeries.lo = N3.frac (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_354e185b05cf3e3d
  have hBridge5 : q11EdgeS000G023082F01AtanSeries.hi = N3.frac (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d70512d24b723552
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082F01AtanSeries.lo) = N3.frac (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082F01AtanSeries.hi) = N3.frac (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082F01AtanShifted.lo = N3.frac (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cc1d611d52f981b
  have hBridge17 : q11EdgeS000G023082F01AtanShifted.hi = N3.frac (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f842055f37a9978
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082F01AtanSeries.lo) = q11EdgeS000G023082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082F01AtanSeries.hi) = q11EdgeS000G023082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fdb37c9257b4b6c0 : q11EdgeS000G023082F01AtanPositive.lo = N3.frac (4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6e41ae6480ddc8a : q11EdgeS000G023082F01AtanPositive.hi = N3.frac (4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F01AtanPositive_exact : atanP q11EdgeS000G023082F01AtanMagnitude = q11EdgeS000G023082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082F01AtanMagnitude q11EdgeS000G023082F01AtanReduced q11EdgeS000G023082F01AtanShifted q11EdgeS000G023082F01AtanPositive
    q11EdgeS000G023082F01AtanReduced_exact q11EdgeS000G023082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F01AtanMagnitude = N3.frac (4883548263153961739981) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (1 : Int) * 51600071925000000000 < (4883548263153961739981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4831948191228961739980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082F01AtanShifted.lo = N3.frac (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cc1d611d52f981b
  have hBridge24 : q11EdgeS000G023082F01AtanShifted.hi = N3.frac (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f842055f37a9978
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1633589744364567313725456289125365876561260332612352916419576146419716307556789356803657799685755484941475540013011155156406612141021090378015191353482378871699 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F01AtanShifted.hi) = N3.frac (4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1633589744223948150276471932404995115685991637428523671765950967781227568640805566180855947020106103177200851554936574555017446844670382598165438356833807498349 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F01AtanShifted.lo) = N3.frac (4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082F01AtanPositive.lo = N3.frac (4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdb37c9257b4b6c0
  have hBridge46 : q11EdgeS000G023082F01AtanPositive.hi = N3.frac (4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6e41ae6480ddc8a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F01AtanShifted.hi) = q11EdgeS000G023082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F01AtanShifted.lo) = q11EdgeS000G023082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082F01AtanValue_exact : atanI q11EdgeS000G023082F01AtanArgument = q11EdgeS000G023082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082F01AtanArgument q11EdgeS000G023082F01AtanMagnitude q11EdgeS000G023082F01AtanPositive q11EdgeS000G023082F01AtanValue
    q11EdgeS000G023082F01AtanMagnitude_exact q11EdgeS000G023082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F01AtanArgument = N3.frac (4883548263153961739981) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (0 : Int) * 51600071925000000000 ≤ (4883548263153961739981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883548263153961739981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F01AtanPositive.lo = N3.frac (4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdb37c9257b4b6c0
  have hBridge10 : q11EdgeS000G023082F01AtanPositive.hi = N3.frac (4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6e41ae6480ddc8a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715491705835 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1454411059468254335668393042298126797218082201295663555783037757701905031165520522594416408108241615847192745387172331118830093993716158120091979184119363520112748749737951232 rfl
  have hInt13 : (4601116344037196597570569977382669728225156957443284708160740208879679598676814801102706110047680193133992402171368349229557008479271303679618401655368786961179531706438968057 : Int) * 1099511627776 < ((1715491705835 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1494586539185379875026489555573857279013890617984533513062459435815901906015450783899921618068165439330041068343346536853373732428471992481651691321149474879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G023082F01AtanPositive.lo) = N3.frac (1715491705835) 1099511627776 := root129_rdn_cert (1715491705835 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715491705837 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1454411075680550291637762748633114233704892289476700528770966701177313260170468631022571394070651491606220253055753364501306960456796007040203014565798602425878453218101428223 rfl
  have hInt17 : (4601116344039878695276831543224760888949866811548669203673385538572060059784668076533773268449284233736369844264112463755805367132586348958273552123627962489223154538945780999 : Int) * 1099511627776 ≤ (1715491705837 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1494586522973083919057119849238869842527080529803496540074530492340493677010502675471766632105755563571013560674765503470896865965392143561540655939470235974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G023082F01AtanPositive.hi) = N3.frac (1715491705837) 1099511627776 := root129_rup_cert (1715491705837 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082F01AtanValue.lo = N3.frac (1715491705835) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G023082F01AtanValue.hi = N3.frac (1715491705837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715491705835 : Int) * 1099511627776 = (1715491705835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082F01AtanPositive.lo) = q11EdgeS000G023082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715491705837 : Int) * 1099511627776 = (1715491705837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082F01AtanPositive.hi) = q11EdgeS000G023082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082F01 : EV := ⟨⟨((813636406829 : Rat) / 549755813888), ((1627272813665 : Rat) / 1099511627776)⟩, ⟨((1498039989561 : Rat) / 1099511627776), ((2996079979125 : Rat) / 2199023255552)⟩, ⟨((1715491705835 : Rat) / 1099511627776), ((1715491705837 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G023082F01AtU_exact : edge q11EdgeS000G023082F01U q11EdgeS000G023082Y = q11EdgeS000G023082F01 := by
  refine q11Edge082_exact q11EdgeS000G023082F01U q11EdgeS000G023082Y q11EdgeS000G023082F01LogArgument q11EdgeS000G023082F01AtanArgument q11EdgeS000G023082F01LogValue q11EdgeS000G023082F01AtanValue q11EdgeS000G023082F01
    q11EdgeS000G023082F01LogArgument_exact q11EdgeS000G023082F01AtanArgument_exact q11EdgeS000G023082F01LogValue_exact q11EdgeS000G023082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F01U = N3.frac (4883548263153961739981) (1250406181029753845000) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (1250406181029753845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250406181029753844999 rfl
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (4883548263153961739981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883548263153961739981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082F01LogValue.lo = N3.frac (1498039989561) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G023082F01LogValue.hi = N3.frac (2996079979125) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1498039989561 : Int) * (1099511627776 : Int) = (1498039989561 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.lo) = N3.frac (1498039989561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996079979125 : Int) * (2199023255552 : Int) = (2996079979125 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.hi) = N3.frac (2996079979125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082F01AtanValue.lo = N3.frac (1715491705835) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G023082F01AtanValue.hi = N3.frac (1715491705837) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1498039989561 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398528361785 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.lo) - (1 : Rat)) = N3.frac (398528361785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (274967227097039276400908959744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4883548263153961739981 : Int) * (398528361785 : Int) * (274967227097039276400908959744000 : Int) = (389246497802546089893439213405217 : Int) * 1250406181029753845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.lo) - (1 : Rat))) = N3.frac (389246497802546089893439213405217) (274967227097039276400908959744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (1715491705835 : Int) * (4296362923391238693764202496 : Int) = (276623423149459194319921875 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082F01AtanValue.lo) = N3.frac (276623423149459194319921875) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (274967227097039276400908959744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (274967227097039276400908959744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((389246497802546089893439213405217 : Int) * 4296362923391238693764202496 + (276623423149459194319921875 : Int) * 274967227097039276400908959744000) * (274967227097039276400908959744000 : Int) = (406950396884111478329914213405217 : Int) * 274967227097039276400908959744000 * 4296362923391238693764202496 := rfl
  have hBridge57 : ((q11EdgeS000G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F01AtanValue.lo)) = N3.frac (406950396884111478329914213405217) (274967227097039276400908959744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996079979125 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797056723573 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.hi) - (1 : Rat)) = N3.frac (797056723573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4883548263153961739981 : Int) * (797056723573 : Int) * (2749672270970392764009089597440000 : Int) = (3892464978040111543723854019272113 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.hi) - (1 : Rat))) = N3.frac (3892464978040111543723854019272113) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (1715491705837 : Int) * (4296362923391238693764202496 : Int) = (276623423149781694769453125 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082F01AtanValue.hi) = N3.frac (276623423149781694769453125) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3892464978040111543723854019272113 : Int) * 4296362923391238693764202496 + (276623423149781694769453125 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (4069503968855971828376304019272113 : Int) * 2749672270970392764009089597440000 * 4296362923391238693764202496 := rfl
  have hBridge77 : ((q11EdgeS000G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F01AtanValue.hi)) = N3.frac (4069503968855971828376304019272113) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274967227097039276400908959744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1627272813658 : Int) * 274967227097039276400908959744000 ≤ (406950396884111478329914213405217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201287259726244184288048176955392 rfl
  have hInt80 : (406950396884111478329914213405217 : Int) * 1099511627776 < ((1627272813658 : Int)+1) * 274967227097039276400908959744000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73679967370795092112860782788607 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F01AtanValue.lo))) = N3.frac (1627272813658) 1099511627776 := root129_rdn_cert (1627272813658 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1627272813665 : Int)-1) * 2749672270970392764009089597440000 < (4069503968855971828376304019272113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850332788171757199270347892850687 rfl
  have hInt84 : (4069503968855971828376304019272113 : Int) * 1099511627776 ≤ (1627272813665 : Int) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 899339482798635564738741704589312 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F01AtanValue.hi))) = N3.frac (1627272813665) 1099511627776 := root129_rup_cert (1627272813665 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082F01.g.lo = N3.frac (813636406829) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1627272813658 : Int) * 549755813888 = (813636406829 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F01AtanValue.lo))) = q11EdgeS000G023082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082F01.g.hi = N3.frac (1627272813665) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1627272813665 : Int) * 1099511627776 = (1627272813665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F01AtanValue.hi))) = q11EdgeS000G023082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082F01.l.lo = N3.frac (1498039989561) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1498039989561 : Int) * 1099511627776 = (1498039989561 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.lo) = q11EdgeS000G023082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082F01.l.hi = N3.frac (2996079979125) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996079979125 : Int) * 2199023255552 = (2996079979125 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F01LogValue.hi) = q11EdgeS000G023082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082F01.a.lo = N3.frac (1715491705835) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715491705835 : Int) * 1099511627776 = (1715491705835 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G023082F01AtanValue.lo = q11EdgeS000G023082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082F01.a.hi = N3.frac (1715491705837) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715491705837 : Int) * 1099511627776 = (1715491705837 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G023082F01AtanValue.hi = q11EdgeS000G023082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082F01_exact : edge (q11EdgeS000G023082X + frequencyEdge 1) q11EdgeS000G023082Y = q11EdgeS000G023082F01 := by
  rw [q11EdgeS000G023082F01U_exact]
  exact q11EdgeS000G023082F01AtU_exact

end Li2Lean.P0.Q11Data
end
