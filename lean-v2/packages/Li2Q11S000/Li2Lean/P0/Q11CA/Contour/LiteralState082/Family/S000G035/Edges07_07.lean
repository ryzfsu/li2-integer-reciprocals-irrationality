/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G035.Coordinates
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
def q11EdgeS000G035082P07U : Rat := ((8002838338310502563 : Rat) / 6254635870208200625)
def q11EdgeS000G035082P07LogArgument : Rat := ((64197365012625061484309357429629568969 : Rat) / 39120469868895095094606185000250390625)
def q11EdgeS000G035082P07AtanArgument : Rat := ((8002838338310502563 : Rat) / 389799363125000000)
theorem q11EdgeS000G035082P07U_exact : q11EdgeS000G035082X - pinnedEdge 7 = q11EdgeS000G035082P07U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6254635870208200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 32 - (36 : Int) * 50037086961665605000) * (6254635870208200625 : Int) = (8002838338310502563 : Int) * 50037086961665605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G035082X - pinnedEdge 7) = N3.frac (8002838338310502563) (6254635870208200625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082P07U = N3.frac (8002838338310502563) (6254635870208200625) := rfl
  have hInt9 : (6254635870208200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6254635870208200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8002838338310502563 : Int) * 6254635870208200625 = (8002838338310502563 : Int) * 6254635870208200625 := rfl
  have hBridge12 : (q11EdgeS000G035082X - pinnedEdge 7) = q11EdgeS000G035082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082P07LogArgument_exact : q11EdgeS000G035082P07U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082P07LogArgument := by
  have hBridge1 : q11EdgeS000G035082P07U = N3.frac (8002838338310502563) (6254635870208200625) := rfl
  have hInt2 : (6254635870208200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6254635870208200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39120469868895095094606185000250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8002838338310502563 : Int) * (8002838338310502563 : Int) * (39120469868895095094606185000250390625 : Int) = (64045421469132405874543732429629568969 : Int) * 6254635870208200625 * 6254635870208200625 := rfl
  have hBridge6 : (q11EdgeS000G035082P07U * q11EdgeS000G035082P07U) = N3.frac (64045421469132405874543732429629568969) (39120469868895095094606185000250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07U ^ 2) = (q11EdgeS000G035082P07U * q11EdgeS000G035082P07U) := pow_two q11EdgeS000G035082P07U
  have hBridge8 : (q11EdgeS000G035082P07U ^ 2) = N3.frac (64045421469132405874543732429629568969) (39120469868895095094606185000250390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (39120469868895095094606185000250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39120469868895095094606185000250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((64045421469132405874543732429629568969 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 39120469868895095094606185000250390625) * (39120469868895095094606185000250390625 : Int) = (64197365012625061484309357429629568969 : Int) * 39120469868895095094606185000250390625 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082P07U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (64197365012625061484309357429629568969) (39120469868895095094606185000250390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082P07LogArgument = N3.frac (64197365012625061484309357429629568969) (39120469868895095094606185000250390625) := rfl
  have hInt23 : (39120469868895095094606185000250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39120469868895095094606185000250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64197365012625061484309357429629568969 : Int) * 39120469868895095094606185000250390625 = (64197365012625061484309357429629568969 : Int) * 39120469868895095094606185000250390625 := rfl
  have hBridge26 : ((q11EdgeS000G035082P07U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082P07AtanArgument_exact : q11EdgeS000G035082P07U / q11EdgeS000G035082Y = q11EdgeS000G035082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G035082P07U = N3.frac (8002838338310502563) (6254635870208200625) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (6254635870208200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389799363125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8002838338310502563 : Int) * 10007417392333121 * (389799363125000000 : Int) = (8002838338310502563 : Int) * 6254635870208200625 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082P07U / q11EdgeS000G035082Y) = N3.frac (8002838338310502563) (389799363125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082P07AtanArgument = N3.frac (8002838338310502563) (389799363125000000) := rfl
  have hInt10 : (389799363125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (389799363125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8002838338310502563 : Int) * 389799363125000000 = (8002838338310502563 : Int) * 389799363125000000 := rfl
  have hBridge13 : (q11EdgeS000G035082P07U / q11EdgeS000G035082Y) = q11EdgeS000G035082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082P07LogK : Int := 1
def q11EdgeS000G035082P07LogDown : Rat := ((902158761647 : Rat) / 1099511627776)
def q11EdgeS000G035082P07LogUp : Rat := ((56384922603 : Rat) / 68719476736)
def q11EdgeS000G035082P07LogY : Rat := ((-197352866129 : Rat) / 2001670389423)
theorem q11EdgeS000G035082P07LogK_exact : logRed q11EdgeS000G035082P07LogArgument = q11EdgeS000G035082P07LogK := by
  have hBridge1 : q11EdgeS000G035082P07LogArgument = N3.frac (64197365012625061484309357429629568969) (39120469868895095094606185000250390625) := rfl
  have hInt2 : (39120469868895095094606185000250390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13738113415245581010340054185637619121 : Int) * 64197365012625061484309357429629568969 + (22544480791234196971048579158548449594 : Int) * 39120469868895095094606185000250390625 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082P07LogArgument.num = (64197365012625061484309357429629568969 : Int) ∧ q11EdgeS000G035082P07LogArgument.den = (39120469868895095094606185000250390625 : Nat) := N3.canonical hInt2 (-13738113415245581010340054185637619121) (22544480791234196971048579158548449594) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 64197365012625061484309357429629568969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (64197365012625061484309357429629568969 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 64197365012625061484309357429629568969 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 39120469868895095094606185000250390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39120469868895095094606185000250390625 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39120469868895095094606185000250390625 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (39120469868895095094606185000250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78240939737790190189212370000500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64197365012625061484309357429629568969 : Int) * 1 * (78240939737790190189212370000500781250 : Int) = (64197365012625061484309357429629568969 : Int) * 39120469868895095094606185000250390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082P07LogArgument / pow2z (1 : Int)) = N3.frac (64197365012625061484309357429629568969) (78240939737790190189212370000500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (78240939737790190189212370000500781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78240939737790190189212370000500781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (64197365012625061484309357429629568969 : Int) * 3 ≤ (4 : Int) * 78240939737790190189212370000500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120371663913285576303921407713114418093 rfl
  have hBridge42 : (q11EdgeS000G035082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (78240939737790190189212370000500781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78240939737790190189212370000500781249 rfl
  have hInt45 : (2 : Int) * 78240939737790190189212370000500781250 ≤ (64197365012625061484309357429629568969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36110215562294804074503332287887144407 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 124 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G035082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64197365012625061484309357429629568969 : Int) - (Nat.log2 39120469868895095094606185000250390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G035082P07LogDown_exact : rdn (q11EdgeS000G035082P07LogArgument / pow2z q11EdgeS000G035082P07LogK) = q11EdgeS000G035082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P07LogArgument = N3.frac (64197365012625061484309357429629568969) (39120469868895095094606185000250390625) := rfl
  have hInt10 : (39120469868895095094606185000250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78240939737790190189212370000500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64197365012625061484309357429629568969 : Int) * 1 * (78240939737790190189212370000500781250 : Int) = (64197365012625061484309357429629568969 : Int) * 39120469868895095094606185000250390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P07LogArgument / pow2z q11EdgeS000G035082P07LogK) = N3.frac (64197365012625061484309357429629568969) (78240939737790190189212370000500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78240939737790190189212370000500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902158761647 : Int) * 78240939737790190189212370000500781250 ≤ (64197365012625061484309357429629568969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19061273980623932654849167450411364194 rfl
  have hInt18 : (64197365012625061484309357429629568969 : Int) * 1099511627776 < ((902158761647 : Int)+1) * 78240939737790190189212370000500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59179665757166257534363202550089417055 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082P07LogArgument / pow2z q11EdgeS000G035082P07LogK)) = N3.frac (902158761647) 1099511627776 := root129_rdn_cert (902158761647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P07LogDown = N3.frac (902158761647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902158761647 : Int) * 1099511627776 = (902158761647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082P07LogArgument / pow2z q11EdgeS000G035082P07LogK)) = q11EdgeS000G035082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P07LogUp_exact : rup (q11EdgeS000G035082P07LogArgument / pow2z q11EdgeS000G035082P07LogK) = q11EdgeS000G035082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P07LogArgument = N3.frac (64197365012625061484309357429629568969) (39120469868895095094606185000250390625) := rfl
  have hInt10 : (39120469868895095094606185000250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78240939737790190189212370000500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64197365012625061484309357429629568969 : Int) * 1 * (78240939737790190189212370000500781250 : Int) = (64197365012625061484309357429629568969 : Int) * 39120469868895095094606185000250390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P07LogArgument / pow2z q11EdgeS000G035082P07LogK) = N3.frac (64197365012625061484309357429629568969) (78240939737790190189212370000500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78240939737790190189212370000500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902158761648 : Int)-1) * 78240939737790190189212370000500781250 < (64197365012625061484309357429629568969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19061273980623932654849167450411364193 rfl
  have hInt18 : (64197365012625061484309357429629568969 : Int) * 1099511627776 ≤ (902158761648 : Int) * 78240939737790190189212370000500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59179665757166257534363202550089417056 rfl
  have hBridge19 : (rup (q11EdgeS000G035082P07LogArgument / pow2z q11EdgeS000G035082P07LogK)) = N3.frac (902158761648) 1099511627776 := root129_rup_cert (902158761648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P07LogUp = N3.frac (56384922603) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902158761648 : Int) * 68719476736 = (56384922603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082P07LogArgument / pow2z q11EdgeS000G035082P07LogK)) = q11EdgeS000G035082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P07LogY_exact : logCoordinate q11EdgeS000G035082P07LogDown = q11EdgeS000G035082P07LogY := by
  have hBridge1 : q11EdgeS000G035082P07LogDown = N3.frac (902158761647) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902158761647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197352866129 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082P07LogDown - (1 : Rat)) = N3.frac (-197352866129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902158761647 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001670389423 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082P07LogDown + (1 : Rat)) = N3.frac (2001670389423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197352866129 : Int) * 1099511627776 * (2001670389423 : Int) = (-197352866129 : Int) * 1099511627776 * (2001670389423 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082P07LogDown - (1 : Rat)) / (q11EdgeS000G035082P07LogDown + (1 : Rat))) = N3.frac (-197352866129) (2001670389423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082P07LogDown = ((q11EdgeS000G035082P07LogDown - (1 : Rat)) / (q11EdgeS000G035082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082P07LogDown = N3.frac (-197352866129) (2001670389423) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt23 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197352866129 : Int) * 2001670389423 = (-197352866129 : Int) * 2001670389423 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082P07LogDown = q11EdgeS000G035082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082P07LogH0 : Rat := ((398840791285222709571563251309898845577043149311741484585341468175920226783405655762275581882508266048164296197693781305625228 : Rat) / 397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865)
def q11EdgeS000G035082P07LogH1 : Rat := ((33267737454584160748659601232988066327501991552229968226835417370212478352824099656506956722021848843 : Rat) / 99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185)
def q11EdgeS000G035082P07LogH2 : Rat := ((4987397749693454960343337969044582806864373605110832287221035723386531346528 : Rat) / 24763733287984711565330975389759329197462472441635250042132514784310570119265)
def q11EdgeS000G035082P07LogH3 : Rat := ((177934452563438372569330348125621485814627598918135 : Rat) / 1236120998700999801322190598263220395530720768406157)
def q11EdgeS000G035082P07LogH4 : Rat := ((4936006801193894236889332 : Rat) / 44073527826821069173002219)
def q11EdgeS000G035082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P07LogP1 : Rat := ((38948153769330995444641 : Rat) / 4006684347892824470272929)
def q11EdgeS000G035082P07LogP2 : Rat := ((1516958682039452228310541947988231093295618881 : Rat) / 16053519463649348069119358419002862279619750239041)
def q11EdgeS000G035082P07LogP3 : Rat := ((59082740009794270326232356704984150904286795997368157414573869866721 : Rat) / 64321385163596653416444091921452803110292136212039610499045492946261221089)
def q11EdgeS000G035082P07LogP4 : Rat := ((2301163643014871924521402078570546309161910078471250964561154697507656802851524388803692161 : Rat) / 257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681)
def q11EdgeS000G035082P07LogP5 : Rat := ((89626075416537129153311940814074486235690686847336466892001873677275317744878022289141813033344638657892681159201 : Rat) / 1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649)
def q11EdgeS000G035082P07LogP6 : Rat := ((3490770167064944654444930752798986259034884107333762613807643316564084691980258381800445171458058513890622728920212382662918378303291841 : Rat) / 4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921)
theorem q11EdgeS000G035082P07LogH6_exact : hsum (q11EdgeS000G035082P07LogY ^ 2) 6 0 = q11EdgeS000G035082P07LogH6 := by
  have hBridge1 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt2 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge6 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge8 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082P07LogH5_exact : hsum (q11EdgeS000G035082P07LogY ^ 2) 5 1 = q11EdgeS000G035082P07LogH5 := by
  have hBridge1 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt2 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge6 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge8 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38948153769330995444641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4006684347892824470272929 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH6)) = q11EdgeS000G035082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 5 0 q11EdgeS000G035082P07LogH6 q11EdgeS000G035082P07LogH5 q11EdgeS000G035082P07LogH6_exact hBridge32
theorem q11EdgeS000G035082P07LogH4_exact : hsum (q11EdgeS000G035082P07LogY ^ 2) 4 2 = q11EdgeS000G035082P07LogH4 := by
  have hBridge1 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt2 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge6 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge8 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P07LogH4 = N3.frac (4936006801193894236889332) (44073527826821069173002219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44073527826821069173002219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38948153769330995444641 : Int) * (1 : Int) * (44073527826821069173002219 : Int) = (38948153769330995444641 : Int) * 4006684347892824470272929 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH5) = N3.frac (38948153769330995444641) (44073527826821069173002219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44073527826821069173002219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44073527826821069173002219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44073527826821069173002219 + (38948153769330995444641 : Int) * 9) * (44073527826821069173002219 : Int) = (4936006801193894236889332 : Int) * 9 * 44073527826821069173002219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH5)) = N3.frac (4936006801193894236889332) (44073527826821069173002219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44073527826821069173002219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44073527826821069173002219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4936006801193894236889332 : Int) * 44073527826821069173002219 = (4936006801193894236889332 : Int) * 44073527826821069173002219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH5)) = q11EdgeS000G035082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 4 1 q11EdgeS000G035082P07LogH5 q11EdgeS000G035082P07LogH4 q11EdgeS000G035082P07LogH5_exact hBridge32
theorem q11EdgeS000G035082P07LogH3_exact : hsum (q11EdgeS000G035082P07LogY ^ 2) 3 3 = q11EdgeS000G035082P07LogH3 := by
  have hBridge1 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt2 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge6 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge8 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P07LogH3 = N3.frac (177934452563438372569330348125621485814627598918135) (1236120998700999801322190598263220395530720768406157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P07LogH4 = N3.frac (4936006801193894236889332) (44073527826821069173002219) := rfl
  have hInt19 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44073527826821069173002219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176588714100142828760312942609031485075817252629451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38948153769330995444641 : Int) * (4936006801193894236889332 : Int) * (176588714100142828760312942609031485075817252629451 : Int) = (192248351899363401288200788084285819830049469812 : Int) * 4006684347892824470272929 * 44073527826821069173002219 := rfl
  have hBridge23 : ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH4) = N3.frac (192248351899363401288200788084285819830049469812) (176588714100142828760312942609031485075817252629451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176588714100142828760312942609031485075817252629451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1236120998700999801322190598263220395530720768406157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176588714100142828760312942609031485075817252629451 + (192248351899363401288200788084285819830049469812 : Int) * 7) * (1236120998700999801322190598263220395530720768406157 : Int) = (177934452563438372569330348125621485814627598918135 : Int) * 7 * 176588714100142828760312942609031485075817252629451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH4)) = N3.frac (177934452563438372569330348125621485814627598918135) (1236120998700999801322190598263220395530720768406157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1236120998700999801322190598263220395530720768406157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1236120998700999801322190598263220395530720768406157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177934452563438372569330348125621485814627598918135 : Int) * 1236120998700999801322190598263220395530720768406157 = (177934452563438372569330348125621485814627598918135 : Int) * 1236120998700999801322190598263220395530720768406157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH4)) = q11EdgeS000G035082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 3 2 q11EdgeS000G035082P07LogH4 q11EdgeS000G035082P07LogH3 q11EdgeS000G035082P07LogH4_exact hBridge32
theorem q11EdgeS000G035082P07LogH2_exact : hsum (q11EdgeS000G035082P07LogY ^ 2) 2 4 = q11EdgeS000G035082P07LogH2 := by
  have hBridge1 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt2 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge6 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge8 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P07LogH2 = N3.frac (4987397749693454960343337969044582806864373605110832287221035723386531346528) (24763733287984711565330975389759329197462472441635250042132514784310570119265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P07LogH3 = N3.frac (177934452563438372569330348125621485814627598918135) (1236120998700999801322190598263220395530720768406157) := rfl
  have hInt19 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1236120998700999801322190598263220395530720768406157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4952746657596942313066195077951865839492494488327050008426502956862114023853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38948153769330995444641 : Int) * (177934452563438372569330348125621485814627598918135 : Int) * (4952746657596942313066195077951865839492494488327050008426502956862114023853 : Int) = (6930218419302529455428578218543393474375823356756455758906553304883464535 : Int) * 4006684347892824470272929 * 1236120998700999801322190598263220395530720768406157 := rfl
  have hBridge23 : ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH3) = N3.frac (6930218419302529455428578218543393474375823356756455758906553304883464535) (4952746657596942313066195077951865839492494488327050008426502956862114023853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4952746657596942313066195077951865839492494488327050008426502956862114023853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24763733287984711565330975389759329197462472441635250042132514784310570119265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4952746657596942313066195077951865839492494488327050008426502956862114023853 + (6930218419302529455428578218543393474375823356756455758906553304883464535 : Int) * 5) * (24763733287984711565330975389759329197462472441635250042132514784310570119265 : Int) = (4987397749693454960343337969044582806864373605110832287221035723386531346528 : Int) * 5 * 4952746657596942313066195077951865839492494488327050008426502956862114023853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH3)) = N3.frac (4987397749693454960343337969044582806864373605110832287221035723386531346528) (24763733287984711565330975389759329197462472441635250042132514784310570119265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24763733287984711565330975389759329197462472441635250042132514784310570119265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24763733287984711565330975389759329197462472441635250042132514784310570119265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4987397749693454960343337969044582806864373605110832287221035723386531346528 : Int) * 24763733287984711565330975389759329197462472441635250042132514784310570119265 = (4987397749693454960343337969044582806864373605110832287221035723386531346528 : Int) * 24763733287984711565330975389759329197462472441635250042132514784310570119265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH3)) = q11EdgeS000G035082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 2 3 q11EdgeS000G035082P07LogH3 q11EdgeS000G035082P07LogH2 q11EdgeS000G035082P07LogH3_exact hBridge32
theorem q11EdgeS000G035082P07LogH1_exact : hsum (q11EdgeS000G035082P07LogY ^ 2) 1 5 = q11EdgeS000G035082P07LogH1 := by
  have hBridge1 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt2 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge6 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge8 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P07LogH1 = N3.frac (33267737454584160748659601232988066327501991552229968226835417370212478352824099656506956722021848843) (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P07LogH2 = N3.frac (4987397749693454960343337969044582806864373605110832287221035723386531346528) (24763733287984711565330975389759329197462472441635250042132514784310570119265) := rfl
  have hInt19 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24763733287984711565330975389759329197462472441635250042132514784310570119265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38948153769330995444641 : Int) * (4987397749693454960343337969044582806864373605110832287221035723386531346528 : Int) * (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 : Int) = (194249934463876062344089432199130923351293301479831997378660477128895078049622038289386719811556448 : Int) * 4006684347892824470272929 * 24763733287984711565330975389759329197462472441635250042132514784310570119265 := rfl
  have hBridge23 : ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH2) = N3.frac (194249934463876062344089432199130923351293301479831997378660477128895078049622038289386719811556448) (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 + (194249934463876062344089432199130923351293301479831997378660477128895078049622038289386719811556448 : Int) * 3) * (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 : Int) = (33267737454584160748659601232988066327501991552229968226835417370212478352824099656506956722021848843 : Int) * 3 * 99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH2)) = N3.frac (33267737454584160748659601232988066327501991552229968226835417370212478352824099656506956722021848843) (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33267737454584160748659601232988066327501991552229968226835417370212478352824099656506956722021848843 : Int) * 99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 = (33267737454584160748659601232988066327501991552229968226835417370212478352824099656506956722021848843 : Int) * 99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH2)) = q11EdgeS000G035082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 1 4 q11EdgeS000G035082P07LogH2 q11EdgeS000G035082P07LogH1 q11EdgeS000G035082P07LogH2_exact hBridge32
theorem q11EdgeS000G035082P07LogH0_exact : hsum (q11EdgeS000G035082P07LogY ^ 2) 0 6 = q11EdgeS000G035082P07LogH0 := by
  have hBridge1 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt2 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge6 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge8 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P07LogH0 = N3.frac (398840791285222709571563251309898845577043149311741484585341468175920226783405655762275581882508266048164296197693781305625228) (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P07LogH1 = N3.frac (33267737454584160748659601232988066327501991552229968226835417370212478352824099656506956722021848843) (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185) := rfl
  have hInt19 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38948153769330995444641 : Int) * (33267737454584160748659601232988066327501991552229968226835417370212478352824099656506956722021848843 : Int) * (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 : Int) = (1295716953938876016341588443291399606820385317481110118969413492098655898409157163011652631971401172823954104961305676400363 : Int) * 4006684347892824470272929 * 99220462560360854058946535402366806212452094752250408688370270679250749824323432854652710006630877185 := rfl
  have hBridge23 : ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH1) = N3.frac (1295716953938876016341588443291399606820385317481110118969413492098655898409157163011652631971401172823954104961305676400363) (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 + (1295716953938876016341588443291399606820385317481110118969413492098655898409157163011652631971401172823954104961305676400363 : Int) * 1) * (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 : Int) = (398840791285222709571563251309898845577043149311741484585341468175920226783405655762275581882508266048164296197693781305625228 : Int) * 1 * 397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH1)) = N3.frac (398840791285222709571563251309898845577043149311741484585341468175920226783405655762275581882508266048164296197693781305625228) (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (398840791285222709571563251309898845577043149311741484585341468175920226783405655762275581882508266048164296197693781305625228 : Int) * 397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 = (398840791285222709571563251309898845577043149311741484585341468175920226783405655762275581882508266048164296197693781305625228 : Int) * 397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P07LogY ^ 2) * q11EdgeS000G035082P07LogH1)) = q11EdgeS000G035082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 0 5 q11EdgeS000G035082P07LogH1 q11EdgeS000G035082P07LogH0 q11EdgeS000G035082P07LogH1_exact hBridge32
theorem q11EdgeS000G035082P07LogP0_exact : (q11EdgeS000G035082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P07LogP0 := by
  have hBridge1 : q11EdgeS000G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082P07LogP1_exact : (q11EdgeS000G035082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P07LogP1 := by
  have hBridge1 : q11EdgeS000G035082P07LogP1 = N3.frac (38948153769330995444641) (4006684347892824470272929) := rfl
  have hBridge2 : q11EdgeS000G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt4 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge8 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge10 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38948153769330995444641 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 1 * 4006684347892824470272929 := rfl
  have hBridge15 : (q11EdgeS000G035082P07LogP0 * (q11EdgeS000G035082P07LogY ^ 2)) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38948153769330995444641 : Int) * 4006684347892824470272929 = (38948153769330995444641 : Int) * 4006684347892824470272929 := rfl
  have hBridge19 : (q11EdgeS000G035082P07LogP0 * (q11EdgeS000G035082P07LogY ^ 2)) = q11EdgeS000G035082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 0 q11EdgeS000G035082P07LogP0 q11EdgeS000G035082P07LogP1 q11EdgeS000G035082P07LogP0_exact hBridge19
theorem q11EdgeS000G035082P07LogP2_exact : (q11EdgeS000G035082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P07LogP2 := by
  have hBridge1 : q11EdgeS000G035082P07LogP2 = N3.frac (1516958682039452228310541947988231093295618881) (16053519463649348069119358419002862279619750239041) := rfl
  have hBridge2 : q11EdgeS000G035082P07LogP1 = N3.frac (38948153769330995444641) (4006684347892824470272929) := rfl
  have hBridge3 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt4 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge8 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge10 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge9.trans hBridge8
  have hInt11 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16053519463649348069119358419002862279619750239041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38948153769330995444641 : Int) * (38948153769330995444641 : Int) * (16053519463649348069119358419002862279619750239041 : Int) = (1516958682039452228310541947988231093295618881 : Int) * 4006684347892824470272929 * 4006684347892824470272929 := rfl
  have hBridge15 : (q11EdgeS000G035082P07LogP1 * (q11EdgeS000G035082P07LogY ^ 2)) = N3.frac (1516958682039452228310541947988231093295618881) (16053519463649348069119358419002862279619750239041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16053519463649348069119358419002862279619750239041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16053519463649348069119358419002862279619750239041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1516958682039452228310541947988231093295618881 : Int) * 16053519463649348069119358419002862279619750239041 = (1516958682039452228310541947988231093295618881 : Int) * 16053519463649348069119358419002862279619750239041 := rfl
  have hBridge19 : (q11EdgeS000G035082P07LogP1 * (q11EdgeS000G035082P07LogY ^ 2)) = q11EdgeS000G035082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 1 q11EdgeS000G035082P07LogP1 q11EdgeS000G035082P07LogP2 q11EdgeS000G035082P07LogP1_exact hBridge19
theorem q11EdgeS000G035082P07LogP3_exact : (q11EdgeS000G035082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P07LogP3 := by
  have hBridge1 : q11EdgeS000G035082P07LogP3 = N3.frac (59082740009794270326232356704984150904286795997368157414573869866721) (64321385163596653416444091921452803110292136212039610499045492946261221089) := rfl
  have hBridge2 : q11EdgeS000G035082P07LogP2 = N3.frac (1516958682039452228310541947988231093295618881) (16053519463649348069119358419002862279619750239041) := rfl
  have hBridge3 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt4 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge8 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge10 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge9.trans hBridge8
  have hInt11 : (16053519463649348069119358419002862279619750239041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64321385163596653416444091921452803110292136212039610499045492946261221089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1516958682039452228310541947988231093295618881 : Int) * (38948153769330995444641 : Int) * (64321385163596653416444091921452803110292136212039610499045492946261221089 : Int) = (59082740009794270326232356704984150904286795997368157414573869866721 : Int) * 16053519463649348069119358419002862279619750239041 * 4006684347892824470272929 := rfl
  have hBridge15 : (q11EdgeS000G035082P07LogP2 * (q11EdgeS000G035082P07LogY ^ 2)) = N3.frac (59082740009794270326232356704984150904286795997368157414573869866721) (64321385163596653416444091921452803110292136212039610499045492946261221089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64321385163596653416444091921452803110292136212039610499045492946261221089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64321385163596653416444091921452803110292136212039610499045492946261221089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59082740009794270326232356704984150904286795997368157414573869866721 : Int) * 64321385163596653416444091921452803110292136212039610499045492946261221089 = (59082740009794270326232356704984150904286795997368157414573869866721 : Int) * 64321385163596653416444091921452803110292136212039610499045492946261221089 := rfl
  have hBridge19 : (q11EdgeS000G035082P07LogP2 * (q11EdgeS000G035082P07LogY ^ 2)) = q11EdgeS000G035082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 2 q11EdgeS000G035082P07LogP2 q11EdgeS000G035082P07LogP3 q11EdgeS000G035082P07LogP2_exact hBridge19
theorem q11EdgeS000G035082P07LogP4_exact : (q11EdgeS000G035082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P07LogP4 := by
  have hBridge1 : q11EdgeS000G035082P07LogP4 = N3.frac (2301163643014871924521402078570546309161910078471250964561154697507656802851524388803692161) (257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681) := rfl
  have hBridge2 : q11EdgeS000G035082P07LogP3 = N3.frac (59082740009794270326232356704984150904286795997368157414573869866721) (64321385163596653416444091921452803110292136212039610499045492946261221089) := rfl
  have hBridge3 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt4 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge8 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge10 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge9.trans hBridge8
  have hInt11 : (64321385163596653416444091921452803110292136212039610499045492946261221089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59082740009794270326232356704984150904286795997368157414573869866721 : Int) * (38948153769330995444641 : Int) * (257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681 : Int) = (2301163643014871924521402078570546309161910078471250964561154697507656802851524388803692161 : Int) * 64321385163596653416444091921452803110292136212039610499045492946261221089 * 4006684347892824470272929 := rfl
  have hBridge15 : (q11EdgeS000G035082P07LogP3 * (q11EdgeS000G035082P07LogY ^ 2)) = N3.frac (2301163643014871924521402078570546309161910078471250964561154697507656802851524388803692161) (257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2301163643014871924521402078570546309161910078471250964561154697507656802851524388803692161 : Int) * 257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681 = (2301163643014871924521402078570546309161910078471250964561154697507656802851524388803692161 : Int) * 257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681 := rfl
  have hBridge19 : (q11EdgeS000G035082P07LogP3 * (q11EdgeS000G035082P07LogY ^ 2)) = q11EdgeS000G035082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 3 q11EdgeS000G035082P07LogP3 q11EdgeS000G035082P07LogP4 q11EdgeS000G035082P07LogP3_exact hBridge19
theorem q11EdgeS000G035082P07LogP5_exact : (q11EdgeS000G035082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P07LogP5 := by
  have hBridge1 : q11EdgeS000G035082P07LogP5 = N3.frac (89626075416537129153311940814074486235690686847336466892001873677275317744878022289141813033344638657892681159201) (1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649) := rfl
  have hBridge2 : q11EdgeS000G035082P07LogP4 = N3.frac (2301163643014871924521402078570546309161910078471250964561154697507656802851524388803692161) (257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681) := rfl
  have hBridge3 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt4 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge8 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge10 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge9.trans hBridge8
  have hInt11 : (257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2301163643014871924521402078570546309161910078471250964561154697507656802851524388803692161 : Int) * (38948153769330995444641 : Int) * (1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649 : Int) = (89626075416537129153311940814074486235690686847336466892001873677275317744878022289141813033344638657892681159201 : Int) * 257715487169768452101159832213939756395979466888962100489273430335716233309930994427669376640599681 * 4006684347892824470272929 := rfl
  have hBridge15 : (q11EdgeS000G035082P07LogP4 * (q11EdgeS000G035082P07LogY ^ 2)) = N3.frac (89626075416537129153311940814074486235690686847336466892001873677275317744878022289141813033344638657892681159201) (1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89626075416537129153311940814074486235690686847336466892001873677275317744878022289141813033344638657892681159201 : Int) * 1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649 = (89626075416537129153311940814074486235690686847336466892001873677275317744878022289141813033344638657892681159201 : Int) * 1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649 := rfl
  have hBridge19 : (q11EdgeS000G035082P07LogP4 * (q11EdgeS000G035082P07LogY ^ 2)) = q11EdgeS000G035082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 4 q11EdgeS000G035082P07LogP4 q11EdgeS000G035082P07LogP5 q11EdgeS000G035082P07LogP4_exact hBridge19
theorem q11EdgeS000G035082P07LogP6_exact : (q11EdgeS000G035082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P07LogP6 := by
  have hBridge1 : q11EdgeS000G035082P07LogP6 = N3.frac (3490770167064944654444930752798986259034884107333762613807643316564084691980258381800445171458058513890622728920212382662918378303291841) (4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921) := rfl
  have hBridge2 : q11EdgeS000G035082P07LogP5 = N3.frac (89626075416537129153311940814074486235690686847336466892001873677275317744878022289141813033344638657892681159201) (1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649) := rfl
  have hBridge3 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hInt4 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge8 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge10 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge9.trans hBridge8
  have hInt11 : (1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89626075416537129153311940814074486235690686847336466892001873677275317744878022289141813033344638657892681159201 : Int) * (38948153769330995444641 : Int) * (4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921 : Int) = (3490770167064944654444930752798986259034884107333762613807643316564084691980258381800445171458058513890622728920212382662918378303291841 : Int) * 1032584608652685281961614708744434924597981205179897076536031310867069015285705191166919296754641207468416472968136300335649 * 4006684347892824470272929 := rfl
  have hBridge15 : (q11EdgeS000G035082P07LogP5 * (q11EdgeS000G035082P07LogY ^ 2)) = N3.frac (3490770167064944654444930752798986259034884107333762613807643316564084691980258381800445171458058513890622728920212382662918378303291841) (4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3490770167064944654444930752798986259034884107333762613807643316564084691980258381800445171458058513890622728920212382662918378303291841 : Int) * 4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921 = (3490770167064944654444930752798986259034884107333762613807643316564084691980258381800445171458058513890622728920212382662918378303291841 : Int) * 4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921 := rfl
  have hBridge19 : (q11EdgeS000G035082P07LogP5 * (q11EdgeS000G035082P07LogY ^ 2)) = q11EdgeS000G035082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07LogY ^ 2) 5 q11EdgeS000G035082P07LogP5 q11EdgeS000G035082P07LogP6 q11EdgeS000G035082P07LogP5_exact hBridge19
def q11EdgeS000G035082P07LogPositive : QI := ⟨((544606042687 : Rat) / 1099511627776), ((272303021345 : Rat) / 549755813888)⟩
theorem q11EdgeS000G035082P07LogPositive_exact : logPos q11EdgeS000G035082P07LogArgument q11EdgeS000G035082P07LogK = q11EdgeS000G035082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082P07LogArgument q11EdgeS000G035082P07LogK q11EdgeS000G035082P07LogDown q11EdgeS000G035082P07LogUp q11EdgeS000G035082P07LogY q11EdgeS000G035082P07LogH0 q11EdgeS000G035082P07LogP6 q11EdgeS000G035082P07LogPositive
    q11EdgeS000G035082P07LogDown_exact q11EdgeS000G035082P07LogUp_exact q11EdgeS000G035082P07LogY_exact q11EdgeS000G035082P07LogH0_exact q11EdgeS000G035082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P07LogDown = N3.frac (902158761647) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P07LogUp = N3.frac (56384922603) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G035082P07LogY = N3.frac (-197352866129) (2001670389423) := rfl
  have hBridge7 : q11EdgeS000G035082P07LogH0 = N3.frac (398840791285222709571563251309898845577043149311741484585341468175920226783405655762275581882508266048164296197693781305625228) (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865) := rfl
  have hBridge8 : q11EdgeS000G035082P07LogP6 = N3.frac (3490770167064944654444930752798986259034884107333762613807643316564084691980258381800445171458058513890622728920212382662918378303291841) (4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902158761647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902158761646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001670389423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001670389422 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197352866129 : Int) * 1 < (0 : Int) * 2001670389423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197352866128 rfl
  have hBridge16 : q11EdgeS000G035082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082P07LogY) = N3.frac (197352866129) (2001670389423) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197352866129) (2001670389423))
  have hInt18 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197352866129 : Int) * (398840791285222709571563251309898845577043149311741484585341468175920226783405655762275581882508266048164296197693781305625228 : Int) * (795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 : Int) = (-78712373289296987258027369281018450763697840401776675695226611844674698337768776660353830359664231636139284213700964540544858456129102412 : Int) * 2001670389423 * 397545074331283833555221662866607445970222763994260374466372054683821570884996498599263929250536864875340342092732475629224865 := rfl
  have hBridge22 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0) = N3.frac (-78712373289296987258027369281018450763697840401776675695226611844674698337768776660353830359664231636139284213700964540544858456129102412) (795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78712373289296987258027369281018450763697840401776675695226611844674698337768776660353830359664231636139284213700964540544858456129102412 : Int) * (795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 : Int) = (-157424746578593974516054738562036901527395680803553351390453223689349396675537553320707660719328463272278568427401929081089716912258204824 : Int) * 1 * 795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) = N3.frac (-157424746578593974516054738562036901527395680803553351390453223689349396675537553320707660719328463272278568427401929081089716912258204824) (795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8281391981648382867084590788159503155873919976069783314454527134866500567203007417859691611902832157736793521226947905445203291963106878524409131449882753593583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197352866129 : Int) * (3490770167064944654444930752798986259034884107333762613807643316564084691980258381800445171458058513890622728920212382662918378303291841 : Int) * (8281391981648382867084590788159503155873919976069783314454527134866500567203007417859691611902832157736793521226947905445203291963106878524409131449882753593583 : Int) = (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489 : Int) * 2001670389423 * 4137240589363751684985196543970439389746312580441081347748282909114352141544137345974658125671834460342615151960476793647528753171860112845338345921 := rfl
  have hBridge32 : ((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) = N3.frac (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489) (8281391981648382867084590788159503155873919976069783314454527134866500567203007417859691611902832157736793521226947905445203291963106878524409131449882753593583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001670389423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197352866129 : Int) * (-197352866129 : Int) * (4006684347892824470272929 : Int) = (38948153769330995444641 : Int) * 2001670389423 * 2001670389423 := rfl
  have hBridge37 : (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) = N3.frac (38948153769330995444641) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082P07LogY ^ 2) = (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogY) := pow_two q11EdgeS000G035082P07LogY
  have hBridge39 : (q11EdgeS000G035082P07LogY ^ 2) = N3.frac (38948153769330995444641) (4006684347892824470272929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4006684347892824470272929 - (38948153769330995444641 : Int) * 1) * (4006684347892824470272929 : Int) = (3967736194123493474828288 : Int) * 1 * 4006684347892824470272929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2)) = N3.frac (3967736194123493474828288) (4006684347892824470272929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8281391981648382867084590788159503155873919976069783314454527134866500567203007417859691611902832157736793521226947905445203291963106878524409131449882753593583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4006684347892824470272929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8200890274920480238184735128985404893582413094300239273596472545756253134719413128905297129956323868380174071595699363775865643116852024683545784885076113227776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3967736194123493474828288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489 : Int) * 4006684347892824470272929 * (8200890274920480238184735128985404893582413094300239273596472545756253134719413128905297129956323868380174071595699363775865643116852024683545784885076113227776 : Int) = (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489 : Int) * 8281391981648382867084590788159503155873919976069783314454527134866500567203007417859691611902832157736793521226947905445203291963106878524409131449882753593583 * (3967736194123493474828288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))) = N3.frac (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489) (8200890274920480238184735128985404893582413094300239273596472545756253134719413128905297129956323868380174071595699363775865643116852024683545784885076113227776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8200890274920480238184735128985404893582413094300239273596472545756253134719413128905297129956323868380174071595699363775865643116852024683545784885076113227776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4100445137460240119092367564492702446791206547150119636798236272878126567359706564452648564978161934190087035797849681887932821558426012341772892442538056613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489 : Int) * (4100445137460240119092367564492702446791206547150119636798236272878126567359706564452648564978161934190087035797849681887932821558426012341772892442538056613888 : Int) = (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489 : Int) * 1 * 8200890274920480238184735128985404893582413094300239273596472545756253134719413128905297129956323868380174071595699363775865643116852024683545784885076113227776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2)))) = N3.frac (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489) (4100445137460240119092367564492702446791206547150119636798236272878126567359706564452648564978161934190087035797849681887932821558426012341772892442538056613888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G035082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G035082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G035082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((56384922603 : Int) * 1099511627776 - (902158761647 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G035082P07LogUp - q11EdgeS000G035082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902158761647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902158761647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902158761647 : Int) = (1 : Int) * 1099511627776 * (902158761647 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082P07LogUp - q11EdgeS000G035082P07LogDown) / q11EdgeS000G035082P07LogDown) = N3.frac (1) (902158761647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4100445137460240119092367564492702446791206547150119636798236272878126567359706564452648564978161934190087035797849681887932821558426012341772892442538056613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (143515579811108404168232864757244585637692229150254187287938269550734429857589729755842699774235667696653046252924738866077648754544910431962051235488831981486080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157424746578593974516054738562036901527395680803553351390453223689349396675537553320707660719328463272278568427401929081089716912258204824 : Int) * 4100445137460240119092367564492702446791206547150119636798236272878126567359706564452648564978161934190087035797849681887932821558426012341772892442538056613888 - (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489 : Int) * 795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895) * (143515579811108404168232864757244585637692229150254187287938269550734429857589729755842699774235667696653046252924738866077648754544910431962051235488831981486080 : Int) = (-28391812038688016849530340748205440485746428658153647588601462543170981248361934334253879820075959052878168313503168116320029084592367644772653661947256753065811 : Int) * 795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 * 4100445137460240119092367564492702446791206547150119636798236272878126567359706564452648564978161934190087035797849681887932821558426012341772892442538056613888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))))) = N3.frac (-28391812038688016849530340748205440485746428658153647588601462543170981248361934334253879820075959052878168313503168116320029084592367644772653661947256753065811) (143515579811108404168232864757244585637692229150254187287938269550734429857589729755842699774235667696653046252924738866077648754544910431962051235488831981486080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (143515579811108404168232864757244585637692229150254187287938269550734429857589729755842699774235667696653046252924738866077648754544910431962051235488831981486080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13686712247000542084525381541943033756036017336869639138025118784974520669707272506317396142409865159669212937633966337783589244322291415401654361294635008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28391812038688016849530340748205440485746428658153647588601462543170981248361934334253879820075959052878168313503168116320029084592367644772653661947256753065811 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 143515579811108404168232864757244585637692229150254187287938269550734429857589729755842699774235667696653046252924738866077648754544910431962051235488831981486080) * (13686712247000542084525381541943033756036017336869639138025118784974520669707272506317396142409865159669212937633966337783589244322291415401654361294635008000000000000000000000 : Int) = (6779251811390646163699318773966815242566306665659367382295641412271968665305683932225584080314529710306073487110248857529415717719147106314269883708466049371040221822314098461 : Int) * 143515579811108404168232864757244585637692229150254187287938269550734429857589729755842699774235667696653046252924738866077648754544910431962051235488831981486080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))))) + ((q11EdgeS000G035082P07LogK : Rat) * L2.lo)) = N3.frac (6779251811390646163699318773966815242566306665659367382295641412271968665305683932225584080314529710306073487110248857529415717719147106314269883708466049371040221822314098461) (13686712247000542084525381541943033756036017336869639138025118784974520669707272506317396142409865159669212937633966337783589244322291415401654361294635008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4100445137460240119092367564492702446791206547150119636798236272878126567359706564452648564978161934190087035797849681887932821558426012341772892442538056613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4348956963972981944491904992643775322354309974250126887513280895476800904775446356237657568916232354444031704634082995941746931955906376726122764711782787317760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157424746578593974516054738562036901527395680803553351390453223689349396675537553320707660719328463272278568427401929081089716912258204824 : Int) * 4100445137460240119092367564492702446791206547150119636798236272878126567359706564452648564978161934190087035797849681887932821558426012341772892442538056613888 + (688913497467874987237464583659813527226221999975669720244644958410853374465798132334293425915366673630104754369035331077923051245743332856890953489 : Int) * 795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895) * (4348956963972981944491904992643775322354309974250126887513280895476800904775446356237657568916232354444031704634082995941746931955906376726122764711782787317760 : Int) = (-860357940564842209233563318154509635299704294280236728745550474628904730341611351455796180327653288274669474131789720712551412467179182763195503898402254130957 : Int) * 795754203749896392424024860485287744878087232066450586694960756516969774931218540099180103284079246846840032906421853270909392484184602895 * 4100445137460240119092367564492702446791206547150119636798236272878126567359706564452648564978161934190087035797849681887932821558426012341772892442538056613888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))))) = N3.frac (-860357940564842209233563318154509635299704294280236728745550474628904730341611351455796180327653288274669474131789720712551412467179182763195503898402254130957) (4348956963972981944491904992643775322354309974250126887513280895476800904775446356237657568916232354444031704634082995941746931955906376726122764711782787317760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4348956963972981944491904992643775322354309974250126887513280895476800904775446356237657568916232354444031704634082995941746931955906376726122764711782787317760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902158761647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (47838526603702801389410954919081528545897409716751395762646089850244809952529909918614233258078555898884348750974912955359216251514970143987350411829610660495360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-860357940564842209233563318154509635299704294280236728745550474628904730341611351455796180327653288274669474131789720712551412467179182763195503898402254130957 : Int) * 902158761647 + (1 : Int) * 4348956963972981944491904992643775322354309974250126887513280895476800904775446356237657568916232354444031704634082995941746931955906376726122764711782787317760) * (47838526603702801389410954919081528545897409716751395762646089850244809952529909918614233258078555898884348750974912955359216251514970143987350411829610660495360 : Int) = (-9463937346160237574304066599964727827765736932254079779885739745234579518038063421322750925697298907758038774477205158144561216158750633665569144514839485621647 : Int) * 4348956963972981944491904992643775322354309974250126887513280895476800904775446356237657568916232354444031704634082995941746931955906376726122764711782787317760 * 902158761647 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))))) + ((q11EdgeS000G035082P07LogUp - q11EdgeS000G035082P07LogDown) / q11EdgeS000G035082P07LogDown)) = N3.frac (-9463937346160237574304066599964727827765736932254079779885739745234579518038063421322750925697298907758038774477205158144561216158750633665569144514839485621647) (47838526603702801389410954919081528545897409716751395762646089850244809952529909918614233258078555898884348750974912955359216251514970143987350411829610660495360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (47838526603702801389410954919081528545897409716751395762646089850244809952529909918614233258078555898884348750974912955359216251514970143987350411829610660495360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4562237415666847361508460513981011252012005778956546379341706261658173556569090835439132047469955053223070979211322112594529748107430471800551453764878336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9463937346160237574304066599964727827765736932254079779885739745234579518038063421322750925697298907758038774477205158144561216158750633665569144514839485621647 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 47838526603702801389410954919081528545897409716751395762646089850244809952529909918614233258078555898884348750974912955359216251514970143987350411829610660495360) * (4562237415666847361508460513981011252012005778956546379341706261658173556569090835439132047469955053223070979211322112594529748107430471800551453764878336000000000000000000000 : Int) = (2259750603803472075279026837521636899455691226598517766226523095186946075231279077180547777774827801847423166212938670155545700028729897948835450902054092676980043017420359073 : Int) * 47838526603702801389410954919081528545897409716751395762646089850244809952529909918614233258078555898884348750974912955359216251514970143987350411829610660495360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))))) + ((q11EdgeS000G035082P07LogUp - q11EdgeS000G035082P07LogDown) / q11EdgeS000G035082P07LogDown)) + ((q11EdgeS000G035082P07LogK : Rat) * L2.hi)) = N3.frac (2259750603803472075279026837521636899455691226598517766226523095186946075231279077180547777774827801847423166212938670155545700028729897948835450902054092676980043017420359073) (4562237415666847361508460513981011252012005778956546379341706261658173556569090835439132047469955053223070979211322112594529748107430471800551453764878336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13686712247000542084525381541943033756036017336869639138025118784974520669707272506317396142409865159669212937633966337783589244322291415401654361294635008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544606042687 : Int) * 13686712247000542084525381541943033756036017336869639138025118784974520669707272506317396142409865159669212937633966337783589244322291415401654361294635008000000000000000000000 ≤ (6779251811390646163699318773966815242566306665659367382295641412271968665305683932225584080314529710306073487110248857529415717719147106314269883708466049371040221822314098461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10862991472317844820179917298694923898831279492687046989068391552355998576487093875024323645819131078889735578521724630118849904115983315624015625051828794220691438008046452736 rfl
  have hInt115 : (6779251811390646163699318773966815242566306665659367382295641412271968665305683932225584080314529710306073487110248857529415717719147106314269883708466049371040221822314098461 : Int) * 1099511627776 < ((544606042687 : Int)+1) * 13686712247000542084525381541943033756036017336869639138025118784974520669707272506317396142409865159669212937633966337783589244322291415401654361294635008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2823720774682697264345464243248109857204737844182592148956727232618522093220178631293072496590734080779477359112241707664739340206308099777638736242806213779308561991953547263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))))) + ((q11EdgeS000G035082P07LogK : Rat) * L2.lo))) = N3.frac (544606042687) 1099511627776 := root129_rdn_cert (544606042687 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4562237415666847361508460513981011252012005778956546379341706261658173556569090835439132047469955053223070979211322112594529748107430471800551453764878336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544606042690 : Int)-1) * 4562237415666847361508460513981011252012005778956546379341706261658173556569090835439132047469955053223070979211322112594529748107430471800551453764878336000000000000000000000 < (2259750603803472075279026837521636899455691226598517766226523095186946075231279077180547777774827801847423166212938670155545700028729897948835450902054092676980043017420359073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1742326726879945404790965691912952549654741428802177479146998329240973918232601879010115446845164729841680651394671206470523576051894462076082156761802957950361728796640411647 rfl
  have hInt119 : (2259750603803472075279026837521636899455691226598517766226523095186946075231279077180547777774827801847423166212938670155545700028729897948835450902054092676980043017420359073 : Int) * 1099511627776 ≤ (544606042690 : Int) * 4562237415666847361508460513981011252012005778956546379341706261658173556569090835439132047469955053223070979211322112594529748107430471800551453764878336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2819910688786901956717494822068058702357264350154368900194707932417199638336488956429016600624790323381390327816650906124006172055536009724469297003075378049638271203359588352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))))) + ((q11EdgeS000G035082P07LogUp - q11EdgeS000G035082P07LogDown) / q11EdgeS000G035082P07LogDown)) + ((q11EdgeS000G035082P07LogK : Rat) * L2.hi))) = N3.frac (544606042690) 1099511627776 := root129_rup_cert (544606042690 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082P07LogPositive.lo = N3.frac (544606042687) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G035082P07LogPositive.hi = N3.frac (272303021345) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544606042687 : Int) * 1099511627776 = (544606042687 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))))) + ((q11EdgeS000G035082P07LogK : Rat) * L2.lo))) = q11EdgeS000G035082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544606042690 : Int) * 549755813888 = (272303021345 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082P07LogY * q11EdgeS000G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P07LogY) * q11EdgeS000G035082P07LogP6) / ((1 : Rat) - (q11EdgeS000G035082P07LogY ^ 2))))) + ((q11EdgeS000G035082P07LogUp - q11EdgeS000G035082P07LogDown) / q11EdgeS000G035082P07LogDown)) + ((q11EdgeS000G035082P07LogK : Rat) * L2.hi))) = q11EdgeS000G035082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082P07LogValue : QI := ⟨((544606042687 : Rat) / 1099511627776), ((272303021345 : Rat) / 549755813888)⟩
theorem q11EdgeS000G035082P07LogValue_exact : logI q11EdgeS000G035082P07LogArgument = q11EdgeS000G035082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082P07LogArgument q11EdgeS000G035082P07LogK q11EdgeS000G035082P07LogPositive q11EdgeS000G035082P07LogValue q11EdgeS000G035082P07LogK_exact q11EdgeS000G035082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P07LogArgument = N3.frac (64197365012625061484309357429629568969) (39120469868895095094606185000250390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39120469868895095094606185000250390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39120469868895095094606185000250390624 rfl
  have hInt7 : (0 : Int) * 39120469868895095094606185000250390625 < (64197365012625061484309357429629568969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64197365012625061484309357429629568968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P07LogPositive.lo = N3.frac (544606042687) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082P07LogPositive.hi = N3.frac (272303021345) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G035082P07LogValue.lo = N3.frac (544606042687) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082P07LogValue.hi = N3.frac (272303021345) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544606042687 : Int) * 1099511627776 = (544606042687 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082P07LogPositive.lo = q11EdgeS000G035082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272303021345 : Int) * 549755813888 = (272303021345 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G035082P07LogPositive.hi = q11EdgeS000G035082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082P07AtanMagnitude : Rat := ((8002838338310502563 : Rat) / 389799363125000000)
def q11EdgeS000G035082P07AtanReduced : Rat := ((389799363125000000 : Rat) / 8002838338310502563)
def q11EdgeS000G035082P07AtanRatio : Rat := ((389799363125000000 : Rat) / 8002838338310502563)
def q11EdgeS000G035082P07AtanDown : Rat := ((53554615767 : Rat) / 1099511627776)
def q11EdgeS000G035082P07AtanUp : Rat := ((6694326971 : Rat) / 137438953472)
def q11EdgeS000G035082P07AtanIndex : Nat := 0
theorem q11EdgeS000G035082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082P07AtanArgument = q11EdgeS000G035082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082P07AtanArgument = N3.frac (8002838338310502563) (389799363125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (389799363125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389799363124999999 rfl
  have hInt5 : (0 : Int) * 389799363125000000 ≤ (8002838338310502563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8002838338310502563 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082P07AtanMagnitude = N3.frac (8002838338310502563) (389799363125000000) := rfl
  have hInt8 : (389799363125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (389799363125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8002838338310502563 : Int) * 389799363125000000 = (8002838338310502563 : Int) * 389799363125000000 := rfl
  have hBridge11 : q11EdgeS000G035082P07AtanArgument = q11EdgeS000G035082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082P07AtanMagnitude = q11EdgeS000G035082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G035082P07AtanMagnitude = N3.frac (8002838338310502563) (389799363125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (389799363125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389799363124999999 rfl
  have hInt5 : (1 : Int) * 389799363125000000 < (8002838338310502563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7613038975185502562 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (389799363125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 389799363125000000 * (8002838338310502563 : Int) = (389799363125000000 : Int) * 1 * (8002838338310502563 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082P07AtanMagnitude) = N3.frac (389799363125000000) (8002838338310502563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082P07AtanReduced = N3.frac (389799363125000000) (8002838338310502563) := rfl
  have hInt14 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (389799363125000000 : Int) * 8002838338310502563 = (389799363125000000 : Int) * 8002838338310502563 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082P07AtanMagnitude) = q11EdgeS000G035082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082P07AtanIndex_exact : atIdx q11EdgeS000G035082P07AtanReduced = q11EdgeS000G035082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G035082P07AtanReduced = N3.frac (389799363125000000) (8002838338310502563) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8002838338310502563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8002838338310502562 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (389799363125000000 : Int) * 8 < (1 : Int) * 8002838338310502563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4884443433310502562 rfl
  have hBridge13 : q11EdgeS000G035082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082P07AtanIndex]
theorem q11EdgeS000G035082P07AtanRatio_exact : (q11EdgeS000G035082P07AtanReduced - (q11EdgeS000G035082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082P07AtanReduced * ((q11EdgeS000G035082P07AtanIndex : Rat) / 4)) = q11EdgeS000G035082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G035082P07AtanReduced = N3.frac (389799363125000000) (8002838338310502563) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((389799363125000000 : Int) * 1 - (0 : Int) * 8002838338310502563) * (8002838338310502563 : Int) = (389799363125000000 : Int) * 8002838338310502563 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082P07AtanReduced - ((q11EdgeS000G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (389799363125000000) (8002838338310502563) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (389799363125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8002838338310502563 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082P07AtanReduced * ((q11EdgeS000G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082P07AtanReduced * ((q11EdgeS000G035082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (389799363125000000 : Int) * 1 * (8002838338310502563 : Int) = (389799363125000000 : Int) * 8002838338310502563 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P07AtanReduced - ((q11EdgeS000G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P07AtanReduced * ((q11EdgeS000G035082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (389799363125000000) (8002838338310502563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082P07AtanRatio = N3.frac (389799363125000000) (8002838338310502563) := rfl
  have hInt35 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8002838338310502563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (389799363125000000 : Int) * 8002838338310502563 = (389799363125000000 : Int) * 8002838338310502563 := rfl
  have hBridge38 : ((q11EdgeS000G035082P07AtanReduced - ((q11EdgeS000G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P07AtanReduced * ((q11EdgeS000G035082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082P07AtanDown_exact : rdn q11EdgeS000G035082P07AtanRatio = q11EdgeS000G035082P07AtanDown := by
  have hBridge1 : q11EdgeS000G035082P07AtanRatio = N3.frac (389799363125000000) (8002838338310502563) := rfl
  have hInt2 : 0 < (8002838338310502563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53554615767 : Int) * 8002838338310502563 ≤ (389799363125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1981139457866289179 rfl
  have hInt4 : (389799363125000000 : Int) * 1099511627776 < ((53554615767 : Int)+1) * 8002838338310502563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6021698880444213383 rfl
  have hBridge5 : (rdn q11EdgeS000G035082P07AtanRatio) = N3.frac (53554615767) 1099511627776 := root129_rdn_cert (53554615767 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53554615767 : Int) * 1099511627776 = (53554615767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082P07AtanRatio) = q11EdgeS000G035082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082P07AtanUp_exact : rup q11EdgeS000G035082P07AtanRatio = q11EdgeS000G035082P07AtanUp := by
  have hBridge1 : q11EdgeS000G035082P07AtanRatio = N3.frac (389799363125000000) (8002838338310502563) := rfl
  have hInt2 : 0 < (8002838338310502563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53554615768 : Int)-1) * 8002838338310502563 < (389799363125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981139457866289178 rfl
  have hInt4 : (389799363125000000 : Int) * 1099511627776 ≤ (53554615768 : Int) * 8002838338310502563 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6021698880444213384 rfl
  have hBridge5 : (rup q11EdgeS000G035082P07AtanRatio) = N3.frac (53554615768) 1099511627776 := root129_rup_cert (53554615768 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P07AtanUp = N3.frac (6694326971) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53554615768 : Int) * 137438953472 = (6694326971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082P07AtanRatio) = q11EdgeS000G035082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082P07AtanH0 : Rat := ((993381122349919325901354111146999742838961438936665248468142927179229387191275721601213317349143813023943174955319402535277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G035082P07AtanH1 : Rat := ((821186399001117900717356147986747018947055629664296190587380558374683261021441976383893756129782441 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G035082P07AtanH2 : Rat := ((135817103515108270196434737804424168076779340500448358093291713397216055757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G035082P07AtanH3 : Rat := ((16046910774757358427959740309573036190402647861991 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G035082P07AtanH4 : Rat := ((13272371143931361876783335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P07AtanP1 : Rat := ((2868096869951004998289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082P07AtanP2 : Rat := ((8225979655422752077896473021052660892927521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082P07AtanP3 : Rat := ((23592906501998641874108781527235714311229487657489183320806011569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082P07AtanP4 : Rat := ((67666741291429019008949443854236935970724460386369362806967591739465805831277759205441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082P07AtanP5 : Rat := ((194074768897731995141387042770599162770074399354099917748018445407594376256718812654809571480083172204490449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082P07AtanP6 : Rat := ((556625237212049791729661076142939884918012178294209033064397729210858181771892896488283806406799530132324204897213312809361841761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082P07AtanH6_exact : hsum (-q11EdgeS000G035082P07AtanDown ^ 2) 6 0 = q11EdgeS000G035082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge8 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (-2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082P07AtanH5_exact : hsum (-q11EdgeS000G035082P07AtanDown ^ 2) 5 1 = q11EdgeS000G035082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge8 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (-2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2868096869951004998289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH6)) = q11EdgeS000G035082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P07AtanDown ^ 2) 5 0 q11EdgeS000G035082P07AtanH6 q11EdgeS000G035082P07AtanH5 q11EdgeS000G035082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9c0d028413e50288 : q11EdgeS000G035082P07AtanH4 = N3.frac (13272371143931361876783335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanH4_exact : hsum (-q11EdgeS000G035082P07AtanDown ^ 2) 4 2 = q11EdgeS000G035082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge8 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (-2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P07AtanH4 = N3.frac (13272371143931361876783335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c0d028413e50288
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2868096869951004998289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2868096869951004998289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH5) = N3.frac (-2868096869951004998289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2868096869951004998289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272371143931361876783335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH5)) = N3.frac (13272371143931361876783335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272371143931361876783335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272371143931361876783335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH5)) = q11EdgeS000G035082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P07AtanDown ^ 2) 4 1 q11EdgeS000G035082P07AtanH5 q11EdgeS000G035082P07AtanH4 q11EdgeS000G035082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c89ef9be4e19c7cb : q11EdgeS000G035082P07AtanH3 = N3.frac (16046910774757358427959740309573036190402647861991) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanH3_exact : hsum (-q11EdgeS000G035082P07AtanDown ^ 2) 3 3 = q11EdgeS000G035082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge8 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (-2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P07AtanH3 = N3.frac (16046910774757358427959740309573036190402647861991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c89ef9be4e19c7cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P07AtanH4 = N3.frac (13272371143931361876783335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c0d028413e50288
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2868096869951004998289 : Int) * (13272371143931361876783335 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4229605126081953182970407186582432258944301535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH4) = N3.frac (-4229605126081953182970407186582432258944301535) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4229605126081953182970407186582432258944301535 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16046910774757358427959740309573036190402647861991 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH4)) = N3.frac (16046910774757358427959740309573036190402647861991) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16046910774757358427959740309573036190402647861991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16046910774757358427959740309573036190402647861991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH4)) = q11EdgeS000G035082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P07AtanDown ^ 2) 3 2 q11EdgeS000G035082P07AtanH4 q11EdgeS000G035082P07AtanH3 q11EdgeS000G035082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c58935d68b2c0e44 : q11EdgeS000G035082P07AtanH2 = N3.frac (135817103515108270196434737804424168076779340500448358093291713397216055757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanH2_exact : hsum (-q11EdgeS000G035082P07AtanDown ^ 2) 2 4 = q11EdgeS000G035082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge8 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (-2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P07AtanH2 = N3.frac (135817103515108270196434737804424168076779340500448358093291713397216055757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c58935d68b2c0e44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P07AtanH3 = N3.frac (16046910774757358427959740309573036190402647861991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c89ef9be4e19c7cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2868096869951004998289 : Int) * (16046910774757358427959740309573036190402647861991 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-46024094565464636295833950556111528387383911794860336414392820463133399 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH3) = N3.frac (-46024094565464636295833950556111528387383911794860336414392820463133399) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-46024094565464636295833950556111528387383911794860336414392820463133399 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135817103515108270196434737804424168076779340500448358093291713397216055757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH3)) = N3.frac (135817103515108270196434737804424168076779340500448358093291713397216055757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135817103515108270196434737804424168076779340500448358093291713397216055757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135817103515108270196434737804424168076779340500448358093291713397216055757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH3)) = q11EdgeS000G035082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P07AtanDown ^ 2) 2 3 q11EdgeS000G035082P07AtanH3 q11EdgeS000G035082P07AtanH2 q11EdgeS000G035082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_79e0028c893555e5 : q11EdgeS000G035082P07AtanH1 = N3.frac (821186399001117900717356147986747018947055629664296190587380558374683261021441976383893756129782441) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanH1_exact : hsum (-q11EdgeS000G035082P07AtanDown ^ 2) 1 5 = q11EdgeS000G035082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge8 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (-2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P07AtanH1 = N3.frac (821186399001117900717356147986747018947055629664296190587380558374683261021441976383893756129782441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79e0028c893555e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P07AtanH2 = N3.frac (135817103515108270196434737804424168076779340500448358093291713397216055757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c58935d68b2c0e44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2868096869951004998289 : Int) * (135817103515108270196434737804424168076779340500448358093291713397216055757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-389536609477493668242402962843515058328537147671708614076820212290444468034878458315549113599773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH2) = N3.frac (-389536609477493668242402962843515058328537147671708614076820212290444468034878458315549113599773) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-389536609477493668242402962843515058328537147671708614076820212290444468034878458315549113599773 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821186399001117900717356147986747018947055629664296190587380558374683261021441976383893756129782441 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH2)) = N3.frac (821186399001117900717356147986747018947055629664296190587380558374683261021441976383893756129782441) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821186399001117900717356147986747018947055629664296190587380558374683261021441976383893756129782441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821186399001117900717356147986747018947055629664296190587380558374683261021441976383893756129782441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH2)) = q11EdgeS000G035082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P07AtanDown ^ 2) 1 4 q11EdgeS000G035082P07AtanH2 q11EdgeS000G035082P07AtanH1 q11EdgeS000G035082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a70ebe3daee6ba72 : q11EdgeS000G035082P07AtanH0 = N3.frac (993381122349919325901354111146999742838961438936665248468142927179229387191275721601213317349143813023943174955319402535277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanH0_exact : hsum (-q11EdgeS000G035082P07AtanDown ^ 2) 0 6 = q11EdgeS000G035082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge8 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (-2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P07AtanH0 = N3.frac (993381122349919325901354111146999742838961438936665248468142927179229387191275721601213317349143813023943174955319402535277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a70ebe3daee6ba72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P07AtanH1 = N3.frac (821186399001117900717356147986747018947055629664296190587380558374683261021441976383893756129782441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79e0028c893555e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2868096869951004998289 : Int) * (821186399001117900717356147986747018947055629664296190587380558374683261021441976383893756129782441 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-785080713540481116174770074159828777975291302585803971660925088919947285208138331200143663709252078879546254188382414483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH1) = N3.frac (-785080713540481116174770074159828777975291302585803971660925088919947285208138331200143663709252078879546254188382414483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-785080713540481116174770074159828777975291302585803971660925088919947285208138331200143663709252078879546254188382414483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993381122349919325901354111146999742838961438936665248468142927179229387191275721601213317349143813023943174955319402535277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH1)) = N3.frac (993381122349919325901354111146999742838961438936665248468142927179229387191275721601213317349143813023943174955319402535277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993381122349919325901354111146999742838961438936665248468142927179229387191275721601213317349143813023943174955319402535277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993381122349919325901354111146999742838961438936665248468142927179229387191275721601213317349143813023943174955319402535277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P07AtanDown ^ 2)) * q11EdgeS000G035082P07AtanH1)) = q11EdgeS000G035082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P07AtanDown ^ 2) 0 5 q11EdgeS000G035082P07AtanH1 q11EdgeS000G035082P07AtanH0 q11EdgeS000G035082P07AtanH1_exact hBridge33
theorem q11EdgeS000G035082P07AtanP0_exact : (q11EdgeS000G035082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_328e2b2bebfc6a56 : q11EdgeS000G035082P07AtanP1 = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanP1_exact : (q11EdgeS000G035082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G035082P07AtanP1 = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_328e2b2bebfc6a56
  have hBridge2 : q11EdgeS000G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge10 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2868096869951004998289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P07AtanP0 * (q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2868096869951004998289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2868096869951004998289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P07AtanP0 * (q11EdgeS000G035082P07AtanDown ^ 2)) = q11EdgeS000G035082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07AtanDown ^ 2) 0 q11EdgeS000G035082P07AtanP0 q11EdgeS000G035082P07AtanP1 q11EdgeS000G035082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb1ae6068616c888 : q11EdgeS000G035082P07AtanP2 = N3.frac (8225979655422752077896473021052660892927521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanP2_exact : (q11EdgeS000G035082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G035082P07AtanP2 = N3.frac (8225979655422752077896473021052660892927521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb1ae6068616c888
  have hBridge2 : q11EdgeS000G035082P07AtanP1 = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_328e2b2bebfc6a56
  have hBridge3 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge10 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2868096869951004998289 : Int) * (2868096869951004998289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8225979655422752077896473021052660892927521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P07AtanP1 * (q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (8225979655422752077896473021052660892927521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8225979655422752077896473021052660892927521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8225979655422752077896473021052660892927521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P07AtanP1 * (q11EdgeS000G035082P07AtanDown ^ 2)) = q11EdgeS000G035082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07AtanDown ^ 2) 1 q11EdgeS000G035082P07AtanP1 q11EdgeS000G035082P07AtanP2 q11EdgeS000G035082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_29897334ad37402d : q11EdgeS000G035082P07AtanP3 = N3.frac (23592906501998641874108781527235714311229487657489183320806011569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanP3_exact : (q11EdgeS000G035082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G035082P07AtanP3 = N3.frac (23592906501998641874108781527235714311229487657489183320806011569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29897334ad37402d
  have hBridge2 : q11EdgeS000G035082P07AtanP2 = N3.frac (8225979655422752077896473021052660892927521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb1ae6068616c888
  have hBridge3 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge10 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8225979655422752077896473021052660892927521 : Int) * (2868096869951004998289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23592906501998641874108781527235714311229487657489183320806011569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P07AtanP2 * (q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (23592906501998641874108781527235714311229487657489183320806011569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23592906501998641874108781527235714311229487657489183320806011569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23592906501998641874108781527235714311229487657489183320806011569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P07AtanP2 * (q11EdgeS000G035082P07AtanDown ^ 2)) = q11EdgeS000G035082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07AtanDown ^ 2) 2 q11EdgeS000G035082P07AtanP2 q11EdgeS000G035082P07AtanP3 q11EdgeS000G035082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d3629bca40151396 : q11EdgeS000G035082P07AtanP4 = N3.frac (67666741291429019008949443854236935970724460386369362806967591739465805831277759205441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanP4_exact : (q11EdgeS000G035082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G035082P07AtanP4 = N3.frac (67666741291429019008949443854236935970724460386369362806967591739465805831277759205441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d3629bca40151396
  have hBridge2 : q11EdgeS000G035082P07AtanP3 = N3.frac (23592906501998641874108781527235714311229487657489183320806011569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29897334ad37402d
  have hBridge3 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge10 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23592906501998641874108781527235714311229487657489183320806011569 : Int) * (2868096869951004998289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (67666741291429019008949443854236935970724460386369362806967591739465805831277759205441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P07AtanP3 * (q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (67666741291429019008949443854236935970724460386369362806967591739465805831277759205441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67666741291429019008949443854236935970724460386369362806967591739465805831277759205441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (67666741291429019008949443854236935970724460386369362806967591739465805831277759205441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P07AtanP3 * (q11EdgeS000G035082P07AtanDown ^ 2)) = q11EdgeS000G035082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07AtanDown ^ 2) 3 q11EdgeS000G035082P07AtanP3 q11EdgeS000G035082P07AtanP4 q11EdgeS000G035082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f65ee674bd6f6a52 : q11EdgeS000G035082P07AtanP5 = N3.frac (194074768897731995141387042770599162770074399354099917748018445407594376256718812654809571480083172204490449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanP5_exact : (q11EdgeS000G035082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G035082P07AtanP5 = N3.frac (194074768897731995141387042770599162770074399354099917748018445407594376256718812654809571480083172204490449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f65ee674bd6f6a52
  have hBridge2 : q11EdgeS000G035082P07AtanP4 = N3.frac (67666741291429019008949443854236935970724460386369362806967591739465805831277759205441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d3629bca40151396
  have hBridge3 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge10 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67666741291429019008949443854236935970724460386369362806967591739465805831277759205441 : Int) * (2868096869951004998289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (194074768897731995141387042770599162770074399354099917748018445407594376256718812654809571480083172204490449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P07AtanP4 * (q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (194074768897731995141387042770599162770074399354099917748018445407594376256718812654809571480083172204490449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194074768897731995141387042770599162770074399354099917748018445407594376256718812654809571480083172204490449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (194074768897731995141387042770599162770074399354099917748018445407594376256718812654809571480083172204490449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P07AtanP4 * (q11EdgeS000G035082P07AtanDown ^ 2)) = q11EdgeS000G035082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07AtanDown ^ 2) 4 q11EdgeS000G035082P07AtanP4 q11EdgeS000G035082P07AtanP5 q11EdgeS000G035082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c09fd133e6d70e41 : q11EdgeS000G035082P07AtanP6 = N3.frac (556625237212049791729661076142939884918012178294209033064397729210858181771892896488283806406799530132324204897213312809361841761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanP6_exact : (q11EdgeS000G035082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G035082P07AtanP6 = N3.frac (556625237212049791729661076142939884918012178294209033064397729210858181771892896488283806406799530132324204897213312809361841761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c09fd133e6d70e41
  have hBridge2 : q11EdgeS000G035082P07AtanP5 = N3.frac (194074768897731995141387042770599162770074399354099917748018445407594376256718812654809571480083172204490449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f65ee674bd6f6a52
  have hBridge3 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53554615767 : Int) * (53554615767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2868096869951004998289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P07AtanDown ^ 2) = (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanDown) := pow_two q11EdgeS000G035082P07AtanDown
  have hBridge10 : (q11EdgeS000G035082P07AtanDown ^ 2) = N3.frac (2868096869951004998289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194074768897731995141387042770599162770074399354099917748018445407594376256718812654809571480083172204490449 : Int) * (2868096869951004998289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (556625237212049791729661076142939884918012178294209033064397729210858181771892896488283806406799530132324204897213312809361841761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P07AtanP5 * (q11EdgeS000G035082P07AtanDown ^ 2)) = N3.frac (556625237212049791729661076142939884918012178294209033064397729210858181771892896488283806406799530132324204897213312809361841761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (556625237212049791729661076142939884918012178294209033064397729210858181771892896488283806406799530132324204897213312809361841761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (556625237212049791729661076142939884918012178294209033064397729210858181771892896488283806406799530132324204897213312809361841761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P07AtanP5 * (q11EdgeS000G035082P07AtanDown ^ 2)) = q11EdgeS000G035082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P07AtanDown ^ 2) 5 q11EdgeS000G035082P07AtanP5 q11EdgeS000G035082P07AtanP6 q11EdgeS000G035082P07AtanP5_exact hBridge19
def q11EdgeS000G035082P07AtanSeries : QI := ⟨((836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Rat) / (5005 * 2 ^ 520)), ((836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G035082P07AtanShifted : QI := ⟨((836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Rat) / (5005 * 2 ^ 520)), ((836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G035082P07AtanPositive : QI := ⟨((498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G035082P07AtanValue : QI := ⟨((836798250913 : Rat) / 549755813888), ((418399125457 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6252f41499d00509 : q11EdgeS000G035082P07AtanSeries.lo = N3.frac (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd63c271543fab63 : q11EdgeS000G035082P07AtanSeries.hi = N3.frac (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanSeries_exact : atser q11EdgeS000G035082P07AtanRatio = q11EdgeS000G035082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082P07AtanRatio q11EdgeS000G035082P07AtanDown q11EdgeS000G035082P07AtanUp q11EdgeS000G035082P07AtanH0 q11EdgeS000G035082P07AtanP6 q11EdgeS000G035082P07AtanSeries
    q11EdgeS000G035082P07AtanDown_exact q11EdgeS000G035082P07AtanUp_exact q11EdgeS000G035082P07AtanH0_exact q11EdgeS000G035082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P07AtanDown = N3.frac (53554615767) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P07AtanUp = N3.frac (6694326971) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G035082P07AtanH0 = N3.frac (993381122349919325901354111146999742838961438936665248468142927179229387191275721601213317349143813023943174955319402535277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a70ebe3daee6ba72
  have hBridge7 : q11EdgeS000G035082P07AtanP6 = N3.frac (556625237212049791729661076142939884918012178294209033064397729210858181771892896488283806406799530132324204897213312809361841761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c09fd133e6d70e41
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (53554615767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53554615767 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (53554615767 : Int) * (993381122349919325901354111146999742838961438936665248468142927179229387191275721601213317349143813023943174955319402535277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (53200144317641145622094670367483382882588389619582540430012979805122290974183642604908641211636831892922567105974187995536765397912459 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanH0) = N3.frac (53200144317641145622094670367483382882588389619582540430012979805122290974183642604908641211636831892922567105974187995536765397912459) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53554615767 : Int) * (556625237212049791729661076142939884918012178294209033064397729210858181771892896488283806406799530132324204897213312809361841761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29809850705106556898554373269970875906563340505973062246944418955154822049121967311706742869364361732432761459944038696542552755981809645687 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanP6) = N3.frac (29809850705106556898554373269970875906563340505973062246944418955154822049121967311706742869364361732432761459944038696542552755981809645687) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29809850705106556898554373269970875906563340505973062246944418955154822049121967311706742869364361732432761459944038696542552755981809645687 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (29809850705106556898554373269970875906563340505973062246944418955154822049121967311706742869364361732432761459944038696542552755981809645687 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanP6) / (13 : Rat)) = N3.frac (29809850705106556898554373269970875906563340505973062246944418955154822049121967311706742869364361732432761459944038696542552755981809645687) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((53200144317641145622094670367483382882588389619582540430012979805122290974183642604908641211636831892922567105974187995536765397912459 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (29809850705106556898554373269970875906563340505973062246944418955154822049121967311706742869364361732432761459944038696542552755981809645687 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanH0) - ((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanP6) / (13 : Rat))) = N3.frac (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((53200144317641145622094670367483382882588389619582540430012979805122290974183642604908641211636831892922567105974187995536765397912459 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (29809850705106556898554373269970875906563340505973062246944418955154822049121967311706742869364361732432761459944038696542552755981809645687 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (836095364946671437378166420755199962638102338105098020380584879894766437767053710702717056256542224670364263631224400632921084932520021004438312987492943997687 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanH0) + ((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanP6) / (13 : Rat))) = N3.frac (836095364946671437378166420755199962638102338105098020380584879894766437767053710702717056256542224670364263631224400632921084932520021004438312987492943997687) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6694326971 : Int) * 1099511627776 - (53554615767 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082P07AtanUp - q11EdgeS000G035082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((836095364946671437378166420755199962638102338105098020380584879894766437767053710702717056256542224670364263631224400632921084932520021004438312987492943997687 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanH0) + ((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P07AtanUp - q11EdgeS000G035082P07AtanDown)) = N3.frac (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082P07AtanSeries.lo = N3.frac (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6252f41499d00509
  have hBridge52 : q11EdgeS000G035082P07AtanSeries.hi = N3.frac (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd63c271543fab63
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanH0) - ((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanP6) / (13 : Rat))) = q11EdgeS000G035082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanH0) + ((q11EdgeS000G035082P07AtanDown * q11EdgeS000G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P07AtanUp - q11EdgeS000G035082P07AtanDown)) = q11EdgeS000G035082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eb39b2c37e95c2ec : q11EdgeS000G035082P07AtanShifted.lo = N3.frac (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0a16a47e8e79e1e : q11EdgeS000G035082P07AtanShifted.hi = N3.frac (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanShifted_exact : atanS q11EdgeS000G035082P07AtanReduced = q11EdgeS000G035082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082P07AtanReduced q11EdgeS000G035082P07AtanRatio q11EdgeS000G035082P07AtanIndex q11EdgeS000G035082P07AtanSeries q11EdgeS000G035082P07AtanShifted
    q11EdgeS000G035082P07AtanIndex_exact q11EdgeS000G035082P07AtanRatio_exact q11EdgeS000G035082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P07AtanSeries.lo = N3.frac (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6252f41499d00509
  have hBridge5 : q11EdgeS000G035082P07AtanSeries.hi = N3.frac (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd63c271543fab63
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082P07AtanSeries.lo) = N3.frac (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082P07AtanSeries.hi) = N3.frac (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082P07AtanShifted.lo = N3.frac (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb39b2c37e95c2ec
  have hBridge17 : q11EdgeS000G035082P07AtanShifted.hi = N3.frac (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0a16a47e8e79e1e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082P07AtanSeries.lo) = q11EdgeS000G035082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082P07AtanSeries.hi) = q11EdgeS000G035082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_07445e1fd45c2607 : q11EdgeS000G035082P07AtanPositive.lo = N3.frac (498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad12802ff57e0494 : q11EdgeS000G035082P07AtanPositive.hi = N3.frac (498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P07AtanPositive_exact : atanP q11EdgeS000G035082P07AtanMagnitude = q11EdgeS000G035082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082P07AtanMagnitude q11EdgeS000G035082P07AtanReduced q11EdgeS000G035082P07AtanShifted q11EdgeS000G035082P07AtanPositive
    q11EdgeS000G035082P07AtanReduced_exact q11EdgeS000G035082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P07AtanMagnitude = N3.frac (8002838338310502563) (389799363125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (389799363125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389799363124999999 rfl
  have hInt7 : (1 : Int) * 389799363125000000 < (8002838338310502563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7613038975185502562 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082P07AtanShifted.lo = N3.frac (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb39b2c37e95c2ec
  have hBridge24 : q11EdgeS000G035082P07AtanShifted.hi = N3.frac (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0a16a47e8e79e1e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (836095364962295788872497961873264856773217135465369754084623060504816518349978696255509983185244356716197040946879334423183725080111738122713150855450926328567 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P07AtanShifted.hi) = N3.frac (498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (836095364946671414424581377823151150751234920227523572326812690295508507619851115233504078432627394656172254220665866659694760775610224666672690881499516818697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P07AtanShifted.lo) = N3.frac (498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082P07AtanPositive.lo = N3.frac (498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07445e1fd45c2607
  have hBridge46 : q11EdgeS000G035082P07AtanPositive.hi = N3.frac (498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad12802ff57e0494
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P07AtanShifted.hi) = q11EdgeS000G035082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P07AtanShifted.lo) = q11EdgeS000G035082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082P07AtanValue_exact : atanI q11EdgeS000G035082P07AtanArgument = q11EdgeS000G035082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082P07AtanArgument q11EdgeS000G035082P07AtanMagnitude q11EdgeS000G035082P07AtanPositive q11EdgeS000G035082P07AtanValue
    q11EdgeS000G035082P07AtanMagnitude_exact q11EdgeS000G035082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P07AtanArgument = N3.frac (8002838338310502563) (389799363125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (389799363125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389799363124999999 rfl
  have hInt7 : (0 : Int) * 389799363125000000 ≤ (8002838338310502563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8002838338310502563 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P07AtanPositive.lo = N3.frac (498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07445e1fd45c2607
  have hBridge10 : q11EdgeS000G035082P07AtanPositive.hi = N3.frac (498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad12802ff57e0494
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1673596501826 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101018035181490598430862831912012308144337602380696474763421478362777483183216649867338387677497766427706630456633176369545508938151645998136995203928979448901416527748661248 rfl
  have hInt13 : (498749923786505123114227451456846654283255291417072106333575322607225446458422277099943428152903178711529123574263962752944843657976859990504739740929970422839875606813531173 : Int) * 1099511627776 < ((1673596501826 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226648364668913202757457456740430366992548266428214310663855987583645509836891273076476948564325239703097126624535586738477138442091481846501190407767558151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G035082P07AtanPositive.lo) = N3.frac (1673596501826) 1099511627776 := root129_rdn_cert (1673596501826 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1673596501828 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 101018518354423481316278963051029717989714827520767750556138565496982189391505765861988466892469666337421036049656830570324207438862735035040190752140353727319828135344603135 rfl
  have hInt17 : (498749923786803134408283626016868969500858846123385279902089081827393581522836793645335750957065778912415054860694129338536014625093929572342011409341184564982645087118107611 : Int) * 1099511627776 ≤ (1673596501828 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226647881495980319872041325601412957147171041288143034871138900449440803628602157081826869349353339793382721031511932537698439941380392809597994859556183872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G035082P07AtanPositive.hi) = N3.frac (1673596501828) 1099511627776 := root129_rup_cert (1673596501828 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082P07AtanValue.lo = N3.frac (836798250913) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G035082P07AtanValue.hi = N3.frac (418399125457) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673596501826 : Int) * 549755813888 = (836798250913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082P07AtanPositive.lo) = q11EdgeS000G035082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673596501828 : Int) * 274877906944 = (418399125457 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082P07AtanPositive.hi) = q11EdgeS000G035082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082P07 : EV := ⟨⟨((-954116278331 : Rat) / 1099511627776), ((-119264534791 : Rat) / 137438953472)⟩, ⟨((544606042687 : Rat) / 2199023255552), ((272303021345 : Rat) / 1099511627776)⟩, ⟨((836798250913 : Rat) / 549755813888), ((418399125457 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G035082P07AtU_exact : edge q11EdgeS000G035082P07U q11EdgeS000G035082Y = q11EdgeS000G035082P07 := by
  refine q11Edge082_exact q11EdgeS000G035082P07U q11EdgeS000G035082Y q11EdgeS000G035082P07LogArgument q11EdgeS000G035082P07AtanArgument q11EdgeS000G035082P07LogValue q11EdgeS000G035082P07AtanValue q11EdgeS000G035082P07
    q11EdgeS000G035082P07LogArgument_exact q11EdgeS000G035082P07AtanArgument_exact q11EdgeS000G035082P07LogValue_exact q11EdgeS000G035082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P07U = N3.frac (8002838338310502563) (6254635870208200625) := rfl
  have hBridge5 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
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
  have hInt17 : 0 < (6254635870208200625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254635870208200624 rfl
  have hInt18 : (0 : Int) * 6254635870208200625 ≤ (8002838338310502563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8002838338310502563 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082P07LogValue.lo = N3.frac (544606042687) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082P07LogValue.hi = N3.frac (272303021345) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544606042687 : Int) * (2199023255552 : Int) = (544606042687 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.lo) = N3.frac (544606042687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272303021345 : Int) * (1099511627776 : Int) = (272303021345 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.hi) = N3.frac (272303021345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082P07AtanValue.lo = N3.frac (836798250913) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G035082P07AtanValue.hi = N3.frac (418399125457) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544606042687 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654417212865 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654417212865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6254635870208200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750817946719510773287092224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8002838338310502563 : Int) * (-1654417212865 : Int) * (2750817946719510773287092224000 : Int) = (-2648006699735365920647179814599 : Int) * 6254635870208200625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.lo) - (1 : Rat))) = N3.frac (-2648006699735365920647179814599) (2750817946719510773287092224000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (836798250913 : Int) * (85963060834984711665221632 : Int) = (8154585631750033744578125 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082P07AtanValue.lo) = N3.frac (8154585631750033744578125) (85963060834984711665221632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750817946719510773287092224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750817946719510773287092224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2648006699735365920647179814599 : Int) * 85963060834984711665221632 + (8154585631750033744578125 : Int) * 2750817946719510773287092224000) * (2750817946719510773287092224000 : Int) = (-2387059959519364840820679814599 : Int) * 2750817946719510773287092224000 * 85963060834984711665221632 := rfl
  have hBridge57 : ((q11EdgeS000G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P07AtanValue.lo)) = N3.frac (-2387059959519364840820679814599) (2750817946719510773287092224000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272303021345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827208606431 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827208606431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6254635870208200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6877044866798776933217730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8002838338310502563 : Int) * (-827208606431 : Int) * (6877044866798776933217730560000 : Int) = (-6620016749326410544110483782653 : Int) * 6254635870208200625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.hi) - (1 : Rat))) = N3.frac (-6620016749326410544110483782653) (6877044866798776933217730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (418399125457 : Int) * (42981530417492355832610816 : Int) = (4077292815879889364328125 : Int) * 10007417392333121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082P07AtanValue.hi) = N3.frac (4077292815879889364328125) (42981530417492355832610816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6877044866798776933217730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6877044866798776933217730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6620016749326410544110483782653 : Int) * 42981530417492355832610816 + (4077292815879889364328125 : Int) * 6877044866798776933217730560000) * (6877044866798776933217730560000 : Int) = (-5967649898785628245817983782653 : Int) * 6877044866798776933217730560000 * 42981530417492355832610816 := rfl
  have hBridge77 : ((q11EdgeS000G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P07AtanValue.hi)) = N3.frac (-5967649898785628245817983782653) (6877044866798776933217730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750817946719510773287092224000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-954116278331 : Int) * 2750817946719510773287092224000 ≤ (-2387059959519364840820679814599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93166629371529490997419442176 rfl
  have hInt80 : (-2387059959519364840820679814599 : Int) * 1099511627776 < ((-954116278331 : Int)+1) * 2750817946719510773287092224000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2657651317347981282289672781823 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P07AtanValue.lo))) = N3.frac (-954116278331) 1099511627776 := root129_rdn_cert (-954116278331 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6877044866798776933217730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-954116278328 : Int)-1) * 6877044866798776933217730560000 < (-5967649898785628245817983782653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 534825416618443063519212470271 rfl
  have hInt84 : (-5967649898785628245817983782653 : Int) * 1099511627776 ≤ (-954116278328 : Int) * 6877044866798776933217730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6342219450180333869698518089728 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P07AtanValue.hi))) = N3.frac (-954116278328) 1099511627776 := root129_rup_cert (-954116278328 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082P07.g.lo = N3.frac (-954116278331) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-954116278331 : Int) * 1099511627776 = (-954116278331 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P07AtanValue.lo))) = q11EdgeS000G035082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082P07.g.hi = N3.frac (-119264534791) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-954116278328 : Int) * 137438953472 = (-119264534791 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P07AtanValue.hi))) = q11EdgeS000G035082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082P07.l.lo = N3.frac (544606042687) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544606042687 : Int) * 2199023255552 = (544606042687 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.lo) = q11EdgeS000G035082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082P07.l.hi = N3.frac (272303021345) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272303021345 : Int) * 1099511627776 = (272303021345 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P07LogValue.hi) = q11EdgeS000G035082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082P07.a.lo = N3.frac (836798250913) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836798250913 : Int) * 549755813888 = (836798250913 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G035082P07AtanValue.lo = q11EdgeS000G035082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082P07.a.hi = N3.frac (418399125457) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (418399125457 : Int) * 274877906944 = (418399125457 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G035082P07AtanValue.hi = q11EdgeS000G035082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082P07_exact : edge (q11EdgeS000G035082X - pinnedEdge 7) q11EdgeS000G035082Y = q11EdgeS000G035082P07 := by
  rw [q11EdgeS000G035082P07U_exact]
  exact q11EdgeS000G035082P07AtU_exact

end Li2Lean.P0.Q11Data
end
