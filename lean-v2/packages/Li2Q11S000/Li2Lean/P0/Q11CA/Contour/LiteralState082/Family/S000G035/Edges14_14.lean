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
def q11EdgeS000G035082E0U : Rat := ((120314429538357826129 : Rat) / 50037086961665605000)
def q11EdgeS000G035082E0LogArgument : Rat := ((14485286341924000145637979636342595124641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082E0AtanArgument : Rat := ((120314429538357826129 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082E0U_exact : q11EdgeS000G035082X = q11EdgeS000G035082E0U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082E0U = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120314429538357826129 : Int) * 50037086961665605000 = (120314429538357826129 : Int) * 50037086961665605000 := rfl
  have hBridge6 : q11EdgeS000G035082X = q11EdgeS000G035082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G035082E0LogArgument_exact : q11EdgeS000G035082E0U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082E0LogArgument := by
  have hBridge1 : q11EdgeS000G035082E0U = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120314429538357826129 : Int) * (120314429538357826129 : Int) * (2503710071609286086054795840016025000000 : Int) = (14475561955140470186612979636342595124641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082E0U * q11EdgeS000G035082E0U) = N3.frac (14475561955140470186612979636342595124641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0U ^ 2) = (q11EdgeS000G035082E0U * q11EdgeS000G035082E0U) := pow_two q11EdgeS000G035082E0U
  have hBridge8 : (q11EdgeS000G035082E0U ^ 2) = N3.frac (14475561955140470186612979636342595124641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14475561955140470186612979636342595124641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (14485286341924000145637979636342595124641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082E0U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (14485286341924000145637979636342595124641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082E0LogArgument = N3.frac (14485286341924000145637979636342595124641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14485286341924000145637979636342595124641 : Int) * 2503710071609286086054795840016025000000 = (14485286341924000145637979636342595124641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082E0U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082E0AtanArgument_exact : q11EdgeS000G035082E0U / q11EdgeS000G035082Y = q11EdgeS000G035082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G035082E0U = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (120314429538357826129 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (120314429538357826129 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082E0U / q11EdgeS000G035082Y) = N3.frac (120314429538357826129) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082E0AtanArgument = N3.frac (120314429538357826129) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120314429538357826129 : Int) * 3118394905000000000 = (120314429538357826129 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082E0U / q11EdgeS000G035082Y) = q11EdgeS000G035082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082E0LogK : Int := 3
def q11EdgeS000G035082E0LogDown : Rat := ((397578501231 : Rat) / 549755813888)
def q11EdgeS000G035082E0LogUp : Rat := ((795157002463 : Rat) / 1099511627776)
def q11EdgeS000G035082E0LogY : Rat := ((-152177312657 : Rat) / 947334315119)
theorem q11EdgeS000G035082E0LogK_exact : logRed q11EdgeS000G035082E0LogArgument = q11EdgeS000G035082E0LogK := by
  have hBridge1 : q11EdgeS000G035082E0LogArgument = N3.frac (14485286341924000145637979636342595124641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-763474137087997945789933550654978579039 : Int) * 14485286341924000145637979636342595124641 + (4417101491014336337619898444277177475011 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082E0LogArgument.num = (14485286341924000145637979636342595124641 : Int) ∧ q11EdgeS000G035082E0LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (-763474137087997945789933550654978579039) (4417101491014336337619898444277177475011) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 14485286341924000145637979636342595124641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14485286341924000145637979636342595124641 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14485286341924000145637979636342595124641 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20029680572874288688438366720128200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14485286341924000145637979636342595124641 : Int) * 1 * (20029680572874288688438366720128200000000 : Int) = (14485286341924000145637979636342595124641 : Int) * 2503710071609286086054795840016025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082E0LogArgument / pow2z (3 : Int)) = N3.frac (14485286341924000145637979636342595124641) (20029680572874288688438366720128200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20029680572874288688438366720128200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20029680572874288688438366720128199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14485286341924000145637979636342595124641 : Int) * 3 ≤ (4 : Int) * 20029680572874288688438366720128200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36662863265725154316839527971485014626077 rfl
  have hBridge42 : (q11EdgeS000G035082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (20029680572874288688438366720128200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20029680572874288688438366720128199999999 rfl
  have hInt45 : (2 : Int) * 20029680572874288688438366720128200000000 ≤ (14485286341924000145637979636342595124641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3396497880023423060037205468771385373923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G035082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14485286341924000145637979636342595124641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G035082E0LogDown_exact : rdn (q11EdgeS000G035082E0LogArgument / pow2z q11EdgeS000G035082E0LogK) = q11EdgeS000G035082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G035082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G035082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E0LogArgument = N3.frac (14485286341924000145637979636342595124641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20029680572874288688438366720128200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14485286341924000145637979636342595124641 : Int) * 1 * (20029680572874288688438366720128200000000 : Int) = (14485286341924000145637979636342595124641 : Int) * 2503710071609286086054795840016025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E0LogArgument / pow2z q11EdgeS000G035082E0LogK) = N3.frac (14485286341924000145637979636342595124641) (20029680572874288688438366720128200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20029680572874288688438366720128200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795157002462 : Int) * 20029680572874288688438366720128200000000 ≤ (14485286341924000145637979636342595124641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12243570762590938950749300342519117628416 rfl
  have hInt18 : (14485286341924000145637979636342595124641 : Int) * 1099511627776 < ((795157002462 : Int)+1) * 20029680572874288688438366720128200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7786109810283349737689066377609082371583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082E0LogArgument / pow2z q11EdgeS000G035082E0LogK)) = N3.frac (795157002462) 1099511627776 := root129_rdn_cert (795157002462 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082E0LogDown = N3.frac (397578501231) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795157002462 : Int) * 549755813888 = (397578501231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082E0LogArgument / pow2z q11EdgeS000G035082E0LogK)) = q11EdgeS000G035082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082E0LogUp_exact : rup (q11EdgeS000G035082E0LogArgument / pow2z q11EdgeS000G035082E0LogK) = q11EdgeS000G035082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G035082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G035082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E0LogArgument = N3.frac (14485286341924000145637979636342595124641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20029680572874288688438366720128200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14485286341924000145637979636342595124641 : Int) * 1 * (20029680572874288688438366720128200000000 : Int) = (14485286341924000145637979636342595124641 : Int) * 2503710071609286086054795840016025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E0LogArgument / pow2z q11EdgeS000G035082E0LogK) = N3.frac (14485286341924000145637979636342595124641) (20029680572874288688438366720128200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20029680572874288688438366720128200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795157002463 : Int)-1) * 20029680572874288688438366720128200000000 < (14485286341924000145637979636342595124641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12243570762590938950749300342519117628415 rfl
  have hInt18 : (14485286341924000145637979636342595124641 : Int) * 1099511627776 ≤ (795157002463 : Int) * 20029680572874288688438366720128200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7786109810283349737689066377609082371584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082E0LogArgument / pow2z q11EdgeS000G035082E0LogK)) = N3.frac (795157002463) 1099511627776 := root129_rup_cert (795157002463 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082E0LogUp = N3.frac (795157002463) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795157002463 : Int) * 1099511627776 = (795157002463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082E0LogArgument / pow2z q11EdgeS000G035082E0LogK)) = q11EdgeS000G035082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082E0LogY_exact : logCoordinate q11EdgeS000G035082E0LogDown = q11EdgeS000G035082E0LogY := by
  have hBridge1 : q11EdgeS000G035082E0LogDown = N3.frac (397578501231) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397578501231 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-152177312657 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082E0LogDown - (1 : Rat)) = N3.frac (-152177312657) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397578501231 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947334315119 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082E0LogDown + (1 : Rat)) = N3.frac (947334315119) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-152177312657 : Int) * 549755813888 * (947334315119 : Int) = (-152177312657 : Int) * 549755813888 * (947334315119 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082E0LogDown - (1 : Rat)) / (q11EdgeS000G035082E0LogDown + (1 : Rat))) = N3.frac (-152177312657) (947334315119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082E0LogDown = ((q11EdgeS000G035082E0LogDown - (1 : Rat)) / (q11EdgeS000G035082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082E0LogDown = N3.frac (-152177312657) (947334315119) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt23 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-152177312657 : Int) * 947334315119 = (-152177312657 : Int) * 947334315119 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082E0LogDown = q11EdgeS000G035082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082E0LogH0 : Rat := ((2034763495339412625257516811619298005153418942016571719174268045870981490615704779294784417511618981428458370604065359199468 : Rat) / 2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465)
def q11EdgeS000G035082E0LogH1 : Rat := ((761035929263929980018801521036515993231376204595082248050449859689591205571177190250994860262024547 : Rat) / 2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065)
def q11EdgeS000G035082E0LogH2 : Rat := ((510323777826858034044989097594929612038068737625128770648215503396683271008 : Rat) / 2504510476520972401911989187491852845583253177198113668243549212549239698665)
def q11EdgeS000G035082E0LogH3 : Rat := ((81368936661829973660438922767934682439104504760495 : Rat) / 558144064231899906045172767592552401703177487627253)
def q11EdgeS000G035082E0LogH4 : Rat := ((10080286761009389703422612 : Rat) / 88846788155596494406431939)
def q11EdgeS000G035082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082E0LogP1 : Rat := ((23157934487506332399649 : Rat) / 897442304601984791984161)
def q11EdgeS000G035082E0LogP2 : Rat := ((536289929727635178248690460089060314655323201 : Rat) / 805402690089321653744838048474101589759274873921)
def q11EdgeS000G035082E0LogP3 : Rat := ((12419367058941950178346328169077034242128288445942057685693993956449 : Rat) / 722802446326398961590761670271819003054329921269296873951962254703965281)
def q11EdgeS000G035082E0LogP4 : Rat := ((287606888727271877691238054993282518095899418625918171261015432257230096534538725768886401 : Rat) / 648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241)
def q11EdgeS000G035082E0LogP5 : Rat := ((6660381487301685639936030188796378373433686883843298589225246711229424799770757859528606889331090291000813273249 : Rat) / 582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801)
def q11EdgeS000G035082E0LogP6 : Rat := ((154240678144732425395350496095072226107189118871775533614927461927433262242855143143149746217620694597515603769124299132717736508689601 : Rat) / 522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961)
theorem q11EdgeS000G035082E0LogH6_exact : hsum (q11EdgeS000G035082E0LogY ^ 2) 6 0 = q11EdgeS000G035082E0LogH6 := by
  have hBridge1 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt2 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge6 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge8 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082E0LogH5_exact : hsum (q11EdgeS000G035082E0LogY ^ 2) 5 1 = q11EdgeS000G035082E0LogH5 := by
  have hBridge1 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt2 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge6 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge8 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23157934487506332399649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 897442304601984791984161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH6)) = q11EdgeS000G035082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 5 0 q11EdgeS000G035082E0LogH6 q11EdgeS000G035082E0LogH5 q11EdgeS000G035082E0LogH6_exact hBridge32
theorem q11EdgeS000G035082E0LogH4_exact : hsum (q11EdgeS000G035082E0LogY ^ 2) 4 2 = q11EdgeS000G035082E0LogH4 := by
  have hBridge1 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt2 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge6 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge8 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E0LogH4 = N3.frac (10080286761009389703422612) (88846788155596494406431939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9871865350621832711825771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23157934487506332399649 : Int) * (1 : Int) * (9871865350621832711825771 : Int) = (23157934487506332399649 : Int) * 897442304601984791984161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH5) = N3.frac (23157934487506332399649) (9871865350621832711825771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9871865350621832711825771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88846788155596494406431939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9871865350621832711825771 + (23157934487506332399649 : Int) * 9) * (88846788155596494406431939 : Int) = (10080286761009389703422612 : Int) * 9 * 9871865350621832711825771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH5)) = N3.frac (10080286761009389703422612) (88846788155596494406431939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88846788155596494406431939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88846788155596494406431939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10080286761009389703422612 : Int) * 88846788155596494406431939 = (10080286761009389703422612 : Int) * 88846788155596494406431939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH5)) = q11EdgeS000G035082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 4 1 q11EdgeS000G035082E0LogH5 q11EdgeS000G035082E0LogH4 q11EdgeS000G035082E0LogH5_exact hBridge32
theorem q11EdgeS000G035082E0LogH3_exact : hsum (q11EdgeS000G035082E0LogY ^ 2) 3 3 = q11EdgeS000G035082E0LogH3 := by
  have hBridge1 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt2 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge6 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge8 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E0LogH3 = N3.frac (81368936661829973660438922767934682439104504760495) (558144064231899906045172767592552401703177487627253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E0LogH4 = N3.frac (10080286761009389703422612) (88846788155596494406431939) := rfl
  have hInt19 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88846788155596494406431939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79734866318842843720738966798936057386168212518179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23157934487506332399649 : Int) * (10080286761009389703422612 : Int) * (79734866318842843720738966798936057386168212518179 : Int) = (233438620426732848528565138428375007562327463188 : Int) * 897442304601984791984161 * 88846788155596494406431939 := rfl
  have hBridge23 : ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH4) = N3.frac (233438620426732848528565138428375007562327463188) (79734866318842843720738966798936057386168212518179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79734866318842843720738966798936057386168212518179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558144064231899906045172767592552401703177487627253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79734866318842843720738966798936057386168212518179 + (233438620426732848528565138428375007562327463188 : Int) * 7) * (558144064231899906045172767592552401703177487627253 : Int) = (81368936661829973660438922767934682439104504760495 : Int) * 7 * 79734866318842843720738966798936057386168212518179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH4)) = N3.frac (81368936661829973660438922767934682439104504760495) (558144064231899906045172767592552401703177487627253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558144064231899906045172767592552401703177487627253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558144064231899906045172767592552401703177487627253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81368936661829973660438922767934682439104504760495 : Int) * 558144064231899906045172767592552401703177487627253 = (81368936661829973660438922767934682439104504760495 : Int) * 558144064231899906045172767592552401703177487627253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH4)) = q11EdgeS000G035082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 3 2 q11EdgeS000G035082E0LogH4 q11EdgeS000G035082E0LogH3 q11EdgeS000G035082E0LogH4_exact hBridge32
theorem q11EdgeS000G035082E0LogH2_exact : hsum (q11EdgeS000G035082E0LogY ^ 2) 2 4 = q11EdgeS000G035082E0LogH2 := by
  have hBridge1 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt2 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge6 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge8 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E0LogH2 = N3.frac (510323777826858034044989097594929612038068737625128770648215503396683271008) (2504510476520972401911989187491852845583253177198113668243549212549239698665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E0LogH3 = N3.frac (81368936661829973660438922767934682439104504760495) (558144064231899906045172767592552401703177487627253) := rfl
  have hInt19 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558144064231899906045172767592552401703177487627253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (500902095304194480382397837498370569116650635439622733648709842509847939733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23157934487506332399649 : Int) * (81368936661829973660438922767934682439104504760495 : Int) * (500902095304194480382397837498370569116650635439622733648709842509847939733 : Int) = (1884336504532710732518252019311808584283620437101207399901132177367066255 : Int) * 897442304601984791984161 * 558144064231899906045172767592552401703177487627253 := rfl
  have hBridge23 : ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH3) = N3.frac (1884336504532710732518252019311808584283620437101207399901132177367066255) (500902095304194480382397837498370569116650635439622733648709842509847939733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (500902095304194480382397837498370569116650635439622733648709842509847939733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2504510476520972401911989187491852845583253177198113668243549212549239698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 500902095304194480382397837498370569116650635439622733648709842509847939733 + (1884336504532710732518252019311808584283620437101207399901132177367066255 : Int) * 5) * (2504510476520972401911989187491852845583253177198113668243549212549239698665 : Int) = (510323777826858034044989097594929612038068737625128770648215503396683271008 : Int) * 5 * 500902095304194480382397837498370569116650635439622733648709842509847939733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH3)) = N3.frac (510323777826858034044989097594929612038068737625128770648215503396683271008) (2504510476520972401911989187491852845583253177198113668243549212549239698665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2504510476520972401911989187491852845583253177198113668243549212549239698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2504510476520972401911989187491852845583253177198113668243549212549239698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (510323777826858034044989097594929612038068737625128770648215503396683271008 : Int) * 2504510476520972401911989187491852845583253177198113668243549212549239698665 = (510323777826858034044989097594929612038068737625128770648215503396683271008 : Int) * 2504510476520972401911989187491852845583253177198113668243549212549239698665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH3)) = q11EdgeS000G035082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 2 3 q11EdgeS000G035082E0LogH3 q11EdgeS000G035082E0LogH2 q11EdgeS000G035082E0LogH3_exact hBridge32
theorem q11EdgeS000G035082E0LogH1_exact : hsum (q11EdgeS000G035082E0LogY ^ 2) 1 5 = q11EdgeS000G035082E0LogH1 := by
  have hBridge1 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt2 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge6 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge8 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E0LogH1 = N3.frac (761035929263929980018801521036515993231376204595082248050449859689591205571177190250994860262024547) (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E0LogH2 = N3.frac (510323777826858034044989097594929612038068737625128770648215503396683271008) (2504510476520972401911989187491852845583253177198113668243549212549239698665) := rfl
  have hInt19 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2504510476520972401911989187491852845583253177198113668243549212549239698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23157934487506332399649 : Int) * (510323777826858034044989097594929612038068737625128770648215503396683271008 : Int) * (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 : Int) = (11818044614331115044488489299552683086763206140964007977071562774963057476146657603853095231076192 : Int) * 897442304601984791984161 * 2504510476520972401911989187491852845583253177198113668243549212549239698665 := rfl
  have hBridge23 : ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH2) = N3.frac (11818044614331115044488489299552683086763206140964007977071562774963057476146657603853095231076192) (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 + (11818044614331115044488489299552683086763206140964007977071562774963057476146657603853095231076192 : Int) * 3) * (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 : Int) = (761035929263929980018801521036515993231376204595082248050449859689591205571177190250994860262024547 : Int) * 3 * 2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH2)) = N3.frac (761035929263929980018801521036515993231376204595082248050449859689591205571177190250994860262024547) (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (761035929263929980018801521036515993231376204595082248050449859689591205571177190250994860262024547 : Int) * 2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 = (761035929263929980018801521036515993231376204595082248050449859689591205571177190250994860262024547 : Int) * 2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH2)) = q11EdgeS000G035082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 1 4 q11EdgeS000G035082E0LogH2 q11EdgeS000G035082E0LogH1 q11EdgeS000G035082E0LogH2_exact hBridge32
theorem q11EdgeS000G035082E0LogH0_exact : hsum (q11EdgeS000G035082E0LogY ^ 2) 0 6 = q11EdgeS000G035082E0LogH0 := by
  have hBridge1 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt2 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge6 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge8 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E0LogH0 = N3.frac (2034763495339412625257516811619298005153418942016571719174268045870981490615704779294784417511618981428458370604065359199468) (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E0LogH1 = N3.frac (761035929263929980018801521036515993231376204595082248050449859689591205571177190250994860262024547) (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065) := rfl
  have hInt19 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23157934487506332399649 : Int) * (761035929263929980018801521036515993231376204595082248050449859689591205571177190250994860262024547 : Int) * (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 : Int) = (17624020192532593757713936941462822102263415875471032418080307296609801023899256856685975064931243749617888710789452184003 : Int) * 897442304601984791984161 * 2247653653948796594922939095210889930433838995362354720220134890743884444285091597941425295092845065 := rfl
  have hBridge23 : ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH1) = N3.frac (17624020192532593757713936941462822102263415875471032418080307296609801023899256856685975064931243749617888710789452184003) (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 + (17624020192532593757713936941462822102263415875471032418080307296609801023899256856685975064931243749617888710789452184003 : Int) * 1) * (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 : Int) = (2034763495339412625257516811619298005153418942016571719174268045870981490615704779294784417511618981428458370604065359199468 : Int) * 1 * 2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH1)) = N3.frac (2034763495339412625257516811619298005153418942016571719174268045870981490615704779294784417511618981428458370604065359199468) (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2034763495339412625257516811619298005153418942016571719174268045870981490615704779294784417511618981428458370604065359199468 : Int) * 2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 = (2034763495339412625257516811619298005153418942016571719174268045870981490615704779294784417511618981428458370604065359199468 : Int) * 2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082E0LogY ^ 2) * q11EdgeS000G035082E0LogH1)) = q11EdgeS000G035082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 0 5 q11EdgeS000G035082E0LogH1 q11EdgeS000G035082E0LogH0 q11EdgeS000G035082E0LogH1_exact hBridge32
theorem q11EdgeS000G035082E0LogP0_exact : (q11EdgeS000G035082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082E0LogP0 := by
  have hBridge1 : q11EdgeS000G035082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082E0LogP1_exact : (q11EdgeS000G035082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082E0LogP1 := by
  have hBridge1 : q11EdgeS000G035082E0LogP1 = N3.frac (23157934487506332399649) (897442304601984791984161) := rfl
  have hBridge2 : q11EdgeS000G035082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt4 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge8 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge10 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23157934487506332399649 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 1 * 897442304601984791984161 := rfl
  have hBridge15 : (q11EdgeS000G035082E0LogP0 * (q11EdgeS000G035082E0LogY ^ 2)) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23157934487506332399649 : Int) * 897442304601984791984161 = (23157934487506332399649 : Int) * 897442304601984791984161 := rfl
  have hBridge19 : (q11EdgeS000G035082E0LogP0 * (q11EdgeS000G035082E0LogY ^ 2)) = q11EdgeS000G035082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 0 q11EdgeS000G035082E0LogP0 q11EdgeS000G035082E0LogP1 q11EdgeS000G035082E0LogP0_exact hBridge19
theorem q11EdgeS000G035082E0LogP2_exact : (q11EdgeS000G035082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082E0LogP2 := by
  have hBridge1 : q11EdgeS000G035082E0LogP2 = N3.frac (536289929727635178248690460089060314655323201) (805402690089321653744838048474101589759274873921) := rfl
  have hBridge2 : q11EdgeS000G035082E0LogP1 = N3.frac (23157934487506332399649) (897442304601984791984161) := rfl
  have hBridge3 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt4 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge8 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge10 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge9.trans hBridge8
  have hInt11 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (805402690089321653744838048474101589759274873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23157934487506332399649 : Int) * (23157934487506332399649 : Int) * (805402690089321653744838048474101589759274873921 : Int) = (536289929727635178248690460089060314655323201 : Int) * 897442304601984791984161 * 897442304601984791984161 := rfl
  have hBridge15 : (q11EdgeS000G035082E0LogP1 * (q11EdgeS000G035082E0LogY ^ 2)) = N3.frac (536289929727635178248690460089060314655323201) (805402690089321653744838048474101589759274873921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (805402690089321653744838048474101589759274873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (805402690089321653744838048474101589759274873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (536289929727635178248690460089060314655323201 : Int) * 805402690089321653744838048474101589759274873921 = (536289929727635178248690460089060314655323201 : Int) * 805402690089321653744838048474101589759274873921 := rfl
  have hBridge19 : (q11EdgeS000G035082E0LogP1 * (q11EdgeS000G035082E0LogY ^ 2)) = q11EdgeS000G035082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 1 q11EdgeS000G035082E0LogP1 q11EdgeS000G035082E0LogP2 q11EdgeS000G035082E0LogP1_exact hBridge19
theorem q11EdgeS000G035082E0LogP3_exact : (q11EdgeS000G035082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082E0LogP3 := by
  have hBridge1 : q11EdgeS000G035082E0LogP3 = N3.frac (12419367058941950178346328169077034242128288445942057685693993956449) (722802446326398961590761670271819003054329921269296873951962254703965281) := rfl
  have hBridge2 : q11EdgeS000G035082E0LogP2 = N3.frac (536289929727635178248690460089060314655323201) (805402690089321653744838048474101589759274873921) := rfl
  have hBridge3 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt4 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge8 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge10 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge9.trans hBridge8
  have hInt11 : (805402690089321653744838048474101589759274873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (722802446326398961590761670271819003054329921269296873951962254703965281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (536289929727635178248690460089060314655323201 : Int) * (23157934487506332399649 : Int) * (722802446326398961590761670271819003054329921269296873951962254703965281 : Int) = (12419367058941950178346328169077034242128288445942057685693993956449 : Int) * 805402690089321653744838048474101589759274873921 * 897442304601984791984161 := rfl
  have hBridge15 : (q11EdgeS000G035082E0LogP2 * (q11EdgeS000G035082E0LogY ^ 2)) = N3.frac (12419367058941950178346328169077034242128288445942057685693993956449) (722802446326398961590761670271819003054329921269296873951962254703965281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (722802446326398961590761670271819003054329921269296873951962254703965281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (722802446326398961590761670271819003054329921269296873951962254703965281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12419367058941950178346328169077034242128288445942057685693993956449 : Int) * 722802446326398961590761670271819003054329921269296873951962254703965281 = (12419367058941950178346328169077034242128288445942057685693993956449 : Int) * 722802446326398961590761670271819003054329921269296873951962254703965281 := rfl
  have hBridge19 : (q11EdgeS000G035082E0LogP2 * (q11EdgeS000G035082E0LogY ^ 2)) = q11EdgeS000G035082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 2 q11EdgeS000G035082E0LogP2 q11EdgeS000G035082E0LogP3 q11EdgeS000G035082E0LogP2_exact hBridge19
theorem q11EdgeS000G035082E0LogP4_exact : (q11EdgeS000G035082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082E0LogP4 := by
  have hBridge1 : q11EdgeS000G035082E0LogP4 = N3.frac (287606888727271877691238054993282518095899418625918171261015432257230096534538725768886401) (648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241) := rfl
  have hBridge2 : q11EdgeS000G035082E0LogP3 = N3.frac (12419367058941950178346328169077034242128288445942057685693993956449) (722802446326398961590761670271819003054329921269296873951962254703965281) := rfl
  have hBridge3 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt4 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge8 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge10 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge9.trans hBridge8
  have hInt11 : (722802446326398961590761670271819003054329921269296873951962254703965281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12419367058941950178346328169077034242128288445942057685693993956449 : Int) * (23157934487506332399649 : Int) * (648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241 : Int) = (287606888727271877691238054993282518095899418625918171261015432257230096534538725768886401 : Int) * 722802446326398961590761670271819003054329921269296873951962254703965281 * 897442304601984791984161 := rfl
  have hBridge15 : (q11EdgeS000G035082E0LogP3 * (q11EdgeS000G035082E0LogY ^ 2)) = N3.frac (287606888727271877691238054993282518095899418625918171261015432257230096534538725768886401) (648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (287606888727271877691238054993282518095899418625918171261015432257230096534538725768886401 : Int) * 648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241 = (287606888727271877691238054993282518095899418625918171261015432257230096534538725768886401 : Int) * 648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241 := rfl
  have hBridge19 : (q11EdgeS000G035082E0LogP3 * (q11EdgeS000G035082E0LogY ^ 2)) = q11EdgeS000G035082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 3 q11EdgeS000G035082E0LogP3 q11EdgeS000G035082E0LogP4 q11EdgeS000G035082E0LogP3_exact hBridge19
theorem q11EdgeS000G035082E0LogP5_exact : (q11EdgeS000G035082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082E0LogP5 := by
  have hBridge1 : q11EdgeS000G035082E0LogP5 = N3.frac (6660381487301685639936030188796378373433686883843298589225246711229424799770757859528606889331090291000813273249) (582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801) := rfl
  have hBridge2 : q11EdgeS000G035082E0LogP4 = N3.frac (287606888727271877691238054993282518095899418625918171261015432257230096534538725768886401) (648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241) := rfl
  have hBridge3 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt4 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge8 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge10 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge9.trans hBridge8
  have hInt11 : (648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (287606888727271877691238054993282518095899418625918171261015432257230096534538725768886401 : Int) * (23157934487506332399649 : Int) * (582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801 : Int) = (6660381487301685639936030188796378373433686883843298589225246711229424799770757859528606889331090291000813273249 : Int) * 648673493203115900410660633538496372419578353639929212184743114211799262419939855105750445914241 * 897442304601984791984161 := rfl
  have hBridge15 : (q11EdgeS000G035082E0LogP4 * (q11EdgeS000G035082E0LogY ^ 2)) = N3.frac (6660381487301685639936030188796378373433686883843298589225246711229424799770757859528606889331090291000813273249) (582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6660381487301685639936030188796378373433686883843298589225246711229424799770757859528606889331090291000813273249 : Int) * 582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801 = (6660381487301685639936030188796378373433686883843298589225246711229424799770757859528606889331090291000813273249 : Int) * 582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801 := rfl
  have hBridge19 : (q11EdgeS000G035082E0LogP4 * (q11EdgeS000G035082E0LogY ^ 2)) = q11EdgeS000G035082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 4 q11EdgeS000G035082E0LogP4 q11EdgeS000G035082E0LogP5 q11EdgeS000G035082E0LogP4_exact hBridge19
theorem q11EdgeS000G035082E0LogP6_exact : (q11EdgeS000G035082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082E0LogP6 := by
  have hBridge1 : q11EdgeS000G035082E0LogP6 = N3.frac (154240678144732425395350496095072226107189118871775533614927461927433262242855143143149746217620694597515603769124299132717736508689601) (522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961) := rfl
  have hBridge2 : q11EdgeS000G035082E0LogP5 = N3.frac (6660381487301685639936030188796378373433686883843298589225246711229424799770757859528606889331090291000813273249) (582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801) := rfl
  have hBridge3 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hInt4 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge8 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge10 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge9.trans hBridge8
  have hInt11 : (582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6660381487301685639936030188796378373433686883843298589225246711229424799770757859528606889331090291000813273249 : Int) * (23157934487506332399649 : Int) * (522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961 : Int) = (154240678144732425395350496095072226107189118871775533614927461927433262242855143143149746217620694597515603769124299132717736508689601 : Int) * 582147034674424251515094624726647960476523961368283026480862262214825884442079515855151065641179722273835636910036336801 * 897442304601984791984161 := rfl
  have hBridge15 : (q11EdgeS000G035082E0LogP5 * (q11EdgeS000G035082E0LogY ^ 2)) = N3.frac (154240678144732425395350496095072226107189118871775533614927461927433262242855143143149746217620694597515603769124299132717736508689601) (522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154240678144732425395350496095072226107189118871775533614927461927433262242855143143149746217620694597515603769124299132717736508689601 : Int) * 522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961 = (154240678144732425395350496095072226107189118871775533614927461927433262242855143143149746217620694597515603769124299132717736508689601 : Int) * 522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961 := rfl
  have hBridge19 : (q11EdgeS000G035082E0LogP5 * (q11EdgeS000G035082E0LogY ^ 2)) = q11EdgeS000G035082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0LogY ^ 2) 5 q11EdgeS000G035082E0LogP5 q11EdgeS000G035082E0LogP6 q11EdgeS000G035082E0LogP5_exact hBridge19
def q11EdgeS000G035082E0LogPositive : QI := ⟨((1930038443595 : Rat) / 1099511627776), ((482509610953 : Rat) / 274877906944)⟩
theorem q11EdgeS000G035082E0LogPositive_exact : logPos q11EdgeS000G035082E0LogArgument q11EdgeS000G035082E0LogK = q11EdgeS000G035082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082E0LogArgument q11EdgeS000G035082E0LogK q11EdgeS000G035082E0LogDown q11EdgeS000G035082E0LogUp q11EdgeS000G035082E0LogY q11EdgeS000G035082E0LogH0 q11EdgeS000G035082E0LogP6 q11EdgeS000G035082E0LogPositive
    q11EdgeS000G035082E0LogDown_exact q11EdgeS000G035082E0LogUp_exact q11EdgeS000G035082E0LogY_exact q11EdgeS000G035082E0LogH0_exact q11EdgeS000G035082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E0LogDown = N3.frac (397578501231) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G035082E0LogUp = N3.frac (795157002463) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082E0LogY = N3.frac (-152177312657) (947334315119) := rfl
  have hBridge7 : q11EdgeS000G035082E0LogH0 = N3.frac (2034763495339412625257516811619298005153418942016571719174268045870981490615704779294784417511618981428458370604065359199468) (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465) := rfl
  have hBridge8 : q11EdgeS000G035082E0LogP6 = N3.frac (154240678144732425395350496095072226107189118871775533614927461927433262242855143143149746217620694597515603769124299132717736508689601) (522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397578501231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397578501230 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947334315119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947334315118 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-152177312657 : Int) * 1 < (0 : Int) * 947334315119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152177312656 rfl
  have hBridge16 : q11EdgeS000G035082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082E0LogY) = N3.frac (152177312657) (947334315119) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-152177312657) (947334315119))
  have hInt18 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-152177312657 : Int) * (2034763495339412625257516811619298005153418942016571719174268045870981490615704779294784417511618981428458370604065359199468 : Int) * (1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 : Int) = (-309644840613315957408546310981223682985088231591761988584046590285632768180886017633151588273077267667094385940923632122160453064066476 : Int) * 947334315119 * 2017139475146880031499802874677835183051155526141100686756187738574371689591805522438098442446687737678840481893275907015465 := rfl
  have hBridge22 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0) = N3.frac (-309644840613315957408546310981223682985088231591761988584046590285632768180886017633151588273077267667094385940923632122160453064066476) (1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-309644840613315957408546310981223682985088231591761988584046590285632768180886017633151588273077267667094385940923632122160453064066476 : Int) * (1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 : Int) = (-619289681226631914817092621962447365970176463183523977168093180571265536361772035266303176546154535334188771881847264244320906128132952 : Int) * 1 * 1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) = N3.frac (-619289681226631914817092621962447365970176463183523977168093180571265536361772035266303176546154535334188771881847264244320906128132952) (1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (494928538184966313805761324308194726827018982520374834725365444200255759334947262686067308868832857986755730666912204152712565453290025406743043401352381359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152177312657 : Int) * (154240678144732425395350496095072226107189118871775533614927461927433262242855143143149746217620694597515603769124299132717736508689601 : Int) * (494928538184966313805761324308194726827018982520374834725365444200255759334947262686067308868832857986755730666912204152712565453290025406743043401352381359 : Int) = (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857 : Int) * 947334315119 * 522443376415426851725861454678560032653594247385198032530392270577825610736148637251111948832921286162465356924792518128789893772573864853408961 := rfl
  have hBridge32 : ((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) = N3.frac (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857) (494928538184966313805761324308194726827018982520374834725365444200255759334947262686067308868832857986755730666912204152712565453290025406743043401352381359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947334315119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-152177312657 : Int) * (-152177312657 : Int) * (897442304601984791984161 : Int) = (23157934487506332399649 : Int) * 947334315119 * 947334315119 := rfl
  have hBridge37 : (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) = N3.frac (23157934487506332399649) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082E0LogY ^ 2) = (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogY) := pow_two q11EdgeS000G035082E0LogY
  have hBridge39 : (q11EdgeS000G035082E0LogY ^ 2) = N3.frac (23157934487506332399649) (897442304601984791984161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 897442304601984791984161 - (23157934487506332399649 : Int) * 1) * (897442304601984791984161 : Int) = (874284370114478459584512 : Int) * 1 * 897442304601984791984161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2)) = N3.frac (874284370114478459584512) (897442304601984791984161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (494928538184966313805761324308194726827018982520374834725365444200255759334947262686067308868832857986755730666912204152712565453290025406743043401352381359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (897442304601984791984161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (482157218397040887624924429800365136403372284738823526487049551651227743816593414943558210046095922464771005573586932664543016399842753179060867327305187328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (874284370114478459584512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857 : Int) * 897442304601984791984161 * (482157218397040887624924429800365136403372284738823526487049551651227743816593414943558210046095922464771005573586932664543016399842753179060867327305187328 : Int) = (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857 : Int) * 494928538184966313805761324308194726827018982520374834725365444200255759334947262686067308868832857986755730666912204152712565453290025406743043401352381359 * (874284370114478459584512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))) = N3.frac (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857) (482157218397040887624924429800365136403372284738823526487049551651227743816593414943558210046095922464771005573586932664543016399842753179060867327305187328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (482157218397040887624924429800365136403372284738823526487049551651227743816593414943558210046095922464771005573586932664543016399842753179060867327305187328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (241078609198520443812462214900182568201686142369411763243524775825613871908296707471779105023047961232385502786793466332271508199921376589530433663652593664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857 : Int) * (241078609198520443812462214900182568201686142369411763243524775825613871908296707471779105023047961232385502786793466332271508199921376589530433663652593664 : Int) = (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857 : Int) * 1 * 482157218397040887624924429800365136403372284738823526487049551651227743816593414943558210046095922464771005573586932664543016399842753179060867327305187328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2)))) = N3.frac (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857) (241078609198520443812462214900182568201686142369411763243524775825613871908296707471779105023047961232385502786793466332271508199921376589530433663652593664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G035082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G035082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G035082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795157002463 : Int) * 549755813888 - (397578501231 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G035082E0LogUp - q11EdgeS000G035082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795157002462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397578501231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795157002462 : Int) = (1 : Int) * 1099511627776 * (397578501231 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082E0LogUp - q11EdgeS000G035082E0LogDown) / q11EdgeS000G035082E0LogDown) = N3.frac (1) (795157002462) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (241078609198520443812462214900182568201686142369411763243524775825613871908296707471779105023047961232385502786793466332271508199921376589530433663652593664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-619289681226631914817092621962447365970176463183523977168093180571265536361772035266303176546154535334188771881847264244320906128132952 : Int) * 241078609198520443812462214900182568201686142369411763243524775825613871908296707471779105023047961232385502786793466332271508199921376589530433663652593664 - (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857 : Int) * 1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335) * (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 : Int) = (-90239214838713754615867042502479537571754666109891266101295291501600911401510921643375359282757143543921420715758155818036627277329299665229601894237894074739 : Int) * 1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 * 241078609198520443812462214900182568201686142369411763243524775825613871908296707471779105023047961232385502786793466332271508199921376589530433663652593664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))))) = N3.frac (-90239214838713754615867042502479537571754666109891266101295291501600911401510921643375359282757143543921420715758155818036627277329299665229601894237894074739) (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-90239214838713754615867042502479537571754666109891266101295291501600911401510921643375359282757143543921420715758155818036627277329299665229601894237894074739 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920) * (26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 : Int) = (46612981369938620203485024444735999695230413639886716261481780286715753639087937079687562867213240643496474669997046548421837912597409898246336284543762026403899720196273917 : Int) * 278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))))) + ((q11EdgeS000G035082E0LogK : Rat) * L2.lo)) = N3.frac (46612981369938620203485024444735999695230413639886716261481780286715753639087937079687562867213240643496474669997046548421837912597409898246336284543762026403899720196273917) (26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (241078609198520443812462214900182568201686142369411763243524775825613871908296707471779105023047961232385502786793466332271508199921376589530433663652593664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-619289681226631914817092621962447365970176463183523977168093180571265536361772035266303176546154535334188771881847264244320906128132952 : Int) * 241078609198520443812462214900182568201686142369411763243524775825613871908296707471779105023047961232385502786793466332271508199921376589530433663652593664 + (23471931902458652996994179278359863749310716537978524471641829816106475393832440182455588637929067604399642810210156112215580926812201008741579857 : Int) * 1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335) * (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 : Int) = (-90239214784493591921187554079422983438743380848983510898564899972108284526304963483622422461284733790305274549594980926451166658111307724293417564044844605069 : Int) * 1910905443187768716570522902666434380905328417098431720044993665057737822005195945273537975047933566644039878692418451823799063116315335 * 241078609198520443812462214900182568201686142369411763243524775825613871908296707471779105023047961232385502786793466332271508199921376589530433663652593664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))))) = N3.frac (-90239214784493591921187554079422983438743380848983510898564899972108284526304963483622422461284733790305274549594980926451166658111307724293417564044844605069) (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795157002462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-90239214784493591921187554079422983438743380848983510898564899972108284526304963483622422461284733790305274549594980926451166658111307724293417564044844605069 : Int) * 795157002462 + (1 : Int) * 278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920) * (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 : Int) = (-90239214784143414795459987034094672435241670902832326155158938950221040774200423242672893470265143331551357165013997982352873559712153866989523624509984480909 : Int) * 278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 * 795157002462 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))))) + ((q11EdgeS000G035082E0LogUp - q11EdgeS000G035082E0LogDown) / q11EdgeS000G035082E0LogDown)) = N3.frac (-90239214784143414795459987034094672435241670902832326155158938950221040774200423242672893470265143331551357165013997982352873559712153866989523624509984480909) (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-90239214784143414795459987034094672435241670902832326155158938950221040774200423242672893470265143331551357165013997982352873559712153866989523624509984480909 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920) * (26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 : Int) = (46612981375142853355993034627045888389452213183428440709204710721390005423121646772541320523182311869975030172855114921277402934567527959224405498948882605523841713208183043 : Int) * 278445793624291112603393858209710866272947494436670586546271116078584022054082697129904866301620395223405255718746453613773591970909189960907650881518745681920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))))) + ((q11EdgeS000G035082E0LogUp - q11EdgeS000G035082E0LogDown) / q11EdgeS000G035082E0LogDown)) + ((q11EdgeS000G035082E0LogK : Rat) * L2.hi)) = N3.frac (46612981375142853355993034627045888389452213183428440709204710721390005423121646772541320523182311869975030172855114921277402934567527959224405498948882605523841713208183043) (26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930038443595 : Int) * 26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 ≤ (46612981369938620203485024444735999695230413639886716261481780286715753639087937079687562867213240643496474669997046548421837912597409898246336284543762026403899720196273917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19475807145893420232713748457750885064261843924668321501477230540192895136000325326071834414618321000853026006198071720543027009299615630928020552805832987276076690641518592 rfl
  have hInt115 : (46612981369938620203485024444735999695230413639886716261481780286715753639087937079687562867213240643496474669997046548421837912597409898246336284543762026403899720196273917 : Int) * 1099511627776 < ((1930038443595 : Int)+1) * 26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7078853043190738912965139692436689920569727123750733154195902935929390902787773689154993807810992203283369993590828045785173518931927906298432358715959012723923309358481407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))))) + ((q11EdgeS000G035082E0LogK : Rat) * L2.lo))) = N3.frac (1930038443595) 1099511627776 := root129_rdn_cert (1930038443595 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930038443812 : Int)-1) * 26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 < (46612981375142853355993034627045888389452213183428440709204710721390005423121646772541320523182311869975030172855114921277402934567527959224405498948882605523841713208183043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5784071143621377196402145862424630044177733156046374745578211075555262403235013069852645306207982212028466985321712840225424568179920158181867121821979266497896772291002367 rfl
  have hInt119 : (46612981375142853355993034627045888389452213183428440709204710721390005423121646772541320523182311869975030172855114921277402934567527959224405498948882605523841713208183043 : Int) * 1099511627776 ≤ (1930038443812 : Int) * 26554660189084159145678888150187574984831571048419054655673133476122286038788099015226828222429313204136395999788899766328200528231543537226452911521792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20770589045462781949276742287762944940653837892372679910094922400567023635553085945374182916221330992107929014467186926102775960051623379044585789699812733502103227708997632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))))) + ((q11EdgeS000G035082E0LogUp - q11EdgeS000G035082E0LogDown) / q11EdgeS000G035082E0LogDown)) + ((q11EdgeS000G035082E0LogK : Rat) * L2.hi))) = N3.frac (1930038443812) 1099511627776 := root129_rup_cert (1930038443812 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082E0LogPositive.lo = N3.frac (1930038443595) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G035082E0LogPositive.hi = N3.frac (482509610953) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930038443595 : Int) * 1099511627776 = (1930038443595 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))))) + ((q11EdgeS000G035082E0LogK : Rat) * L2.lo))) = q11EdgeS000G035082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930038443812 : Int) * 274877906944 = (482509610953 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082E0LogY * q11EdgeS000G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E0LogY) * q11EdgeS000G035082E0LogP6) / ((1 : Rat) - (q11EdgeS000G035082E0LogY ^ 2))))) + ((q11EdgeS000G035082E0LogUp - q11EdgeS000G035082E0LogDown) / q11EdgeS000G035082E0LogDown)) + ((q11EdgeS000G035082E0LogK : Rat) * L2.hi))) = q11EdgeS000G035082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082E0LogValue : QI := ⟨((1930038443595 : Rat) / 1099511627776), ((482509610953 : Rat) / 274877906944)⟩
theorem q11EdgeS000G035082E0LogValue_exact : logI q11EdgeS000G035082E0LogArgument = q11EdgeS000G035082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082E0LogArgument q11EdgeS000G035082E0LogK q11EdgeS000G035082E0LogPositive q11EdgeS000G035082E0LogValue q11EdgeS000G035082E0LogK_exact q11EdgeS000G035082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E0LogArgument = N3.frac (14485286341924000145637979636342595124641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (14485286341924000145637979636342595124641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14485286341924000145637979636342595124640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082E0LogPositive.lo = N3.frac (1930038443595) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082E0LogPositive.hi = N3.frac (482509610953) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G035082E0LogValue.lo = N3.frac (1930038443595) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082E0LogValue.hi = N3.frac (482509610953) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930038443595 : Int) * 1099511627776 = (1930038443595 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082E0LogPositive.lo = q11EdgeS000G035082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482509610953 : Int) * 274877906944 = (482509610953 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G035082E0LogPositive.hi = q11EdgeS000G035082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082E0AtanMagnitude : Rat := ((120314429538357826129 : Rat) / 3118394905000000000)
def q11EdgeS000G035082E0AtanReduced : Rat := ((3118394905000000000 : Rat) / 120314429538357826129)
def q11EdgeS000G035082E0AtanRatio : Rat := ((3118394905000000000 : Rat) / 120314429538357826129)
def q11EdgeS000G035082E0AtanDown : Rat := ((7124480977 : Rat) / 274877906944)
def q11EdgeS000G035082E0AtanUp : Rat := ((28497923909 : Rat) / 1099511627776)
def q11EdgeS000G035082E0AtanIndex : Nat := 0
theorem q11EdgeS000G035082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082E0AtanArgument = q11EdgeS000G035082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082E0AtanArgument = N3.frac (120314429538357826129) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (120314429538357826129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120314429538357826129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082E0AtanMagnitude = N3.frac (120314429538357826129) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120314429538357826129 : Int) * 3118394905000000000 = (120314429538357826129 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082E0AtanArgument = q11EdgeS000G035082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082E0AtanMagnitude = q11EdgeS000G035082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G035082E0AtanMagnitude = N3.frac (120314429538357826129) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (120314429538357826129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117196034633357826128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (120314429538357826129 : Int) = (3118394905000000000 : Int) * 1 * (120314429538357826129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082E0AtanMagnitude) = N3.frac (3118394905000000000) (120314429538357826129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082E0AtanReduced = N3.frac (3118394905000000000) (120314429538357826129) := rfl
  have hInt14 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 120314429538357826129 = (3118394905000000000 : Int) * 120314429538357826129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082E0AtanMagnitude) = q11EdgeS000G035082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082E0AtanIndex_exact : atIdx q11EdgeS000G035082E0AtanReduced = q11EdgeS000G035082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G035082E0AtanReduced = N3.frac (3118394905000000000) (120314429538357826129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (120314429538357826129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120314429538357826128 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 120314429538357826129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95367270298357826128 rfl
  have hBridge13 : q11EdgeS000G035082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082E0AtanIndex]
theorem q11EdgeS000G035082E0AtanRatio_exact : (q11EdgeS000G035082E0AtanReduced - (q11EdgeS000G035082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082E0AtanReduced * ((q11EdgeS000G035082E0AtanIndex : Rat) / 4)) = q11EdgeS000G035082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G035082E0AtanReduced = N3.frac (3118394905000000000) (120314429538357826129) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 120314429538357826129) * (120314429538357826129 : Int) = (3118394905000000000 : Int) * 120314429538357826129 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082E0AtanReduced - ((q11EdgeS000G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (120314429538357826129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 120314429538357826129 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082E0AtanReduced * ((q11EdgeS000G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082E0AtanReduced * ((q11EdgeS000G035082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (120314429538357826129 : Int) = (3118394905000000000 : Int) * 120314429538357826129 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082E0AtanReduced - ((q11EdgeS000G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082E0AtanReduced * ((q11EdgeS000G035082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (120314429538357826129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082E0AtanRatio = N3.frac (3118394905000000000) (120314429538357826129) := rfl
  have hInt35 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (120314429538357826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 120314429538357826129 = (3118394905000000000 : Int) * 120314429538357826129 := rfl
  have hBridge38 : ((q11EdgeS000G035082E0AtanReduced - ((q11EdgeS000G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082E0AtanReduced * ((q11EdgeS000G035082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082E0AtanDown_exact : rdn q11EdgeS000G035082E0AtanRatio = q11EdgeS000G035082E0AtanDown := by
  have hBridge1 : q11EdgeS000G035082E0AtanRatio = N3.frac (3118394905000000000) (120314429538357826129) := rfl
  have hInt2 : 0 < (120314429538357826129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28497923908 : Int) * 120314429538357826129 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26385984979463807868 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((28497923908 : Int)+1) * 120314429538357826129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93928444558894018260 rfl
  have hBridge5 : (rdn q11EdgeS000G035082E0AtanRatio) = N3.frac (28497923908) 1099511627776 := root129_rdn_cert (28497923908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28497923908 : Int) * 274877906944 = (7124480977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082E0AtanRatio) = q11EdgeS000G035082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082E0AtanUp_exact : rup q11EdgeS000G035082E0AtanRatio = q11EdgeS000G035082E0AtanUp := by
  have hBridge1 : q11EdgeS000G035082E0AtanRatio = N3.frac (3118394905000000000) (120314429538357826129) := rfl
  have hInt2 : 0 < (120314429538357826129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28497923909 : Int)-1) * 120314429538357826129 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26385984979463807867 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (28497923909 : Int) * 120314429538357826129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93928444558894018261 rfl
  have hBridge5 : (rup q11EdgeS000G035082E0AtanRatio) = N3.frac (28497923909) 1099511627776 := root129_rup_cert (28497923909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082E0AtanUp = N3.frac (28497923909) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28497923909 : Int) * 1099511627776 = (28497923909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082E0AtanRatio) = q11EdgeS000G035082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082E0AtanH0 : Rat := ((8531086972360831616942598656023831788085083963139001990145602548493383725171939216725756185931830828536978631870357093 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G035082E0AtanH1 : Rat := ((37629258866315236591792525201981858335033888140636898169866580188411698620313629613560494202043 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G035082E0AtanH2 : Rat := ((298788523311323199887066721893020794272144464269496392382966136602991653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G035082E0AtanH3 : Rat := ((564894939505577714029578294523578589848570694399 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G035082E0AtanH4 : Rat := ((830679676922332843739735 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G035082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082E0AtanP1 : Rat := ((50758229191634874529 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G035082E0AtanP2 : Rat := ((2576397830670534728182423417745572971841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G035082E0AtanP3 : Rat := ((130773391578005900302871912185468288523740258092963685137889 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G035082E0AtanP4 : Rat := ((6637825781883837337707287896940431851146601605157089016344039057733820578929281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G035082E0AtanP5 : Rat := ((336924282371002777842767343506412355918453057627885308654004230259371441116101113526259905599183649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G035082E0AtanP6 : Rat := ((17101679944814464535319794775229322493128320358194441536691835981986443543420947152210846414203747625140564140943376321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G035082E0AtanH6_exact : hsum (-q11EdgeS000G035082E0AtanDown ^ 2) 6 0 = q11EdgeS000G035082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge8 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (-50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082E0AtanH5_exact : hsum (-q11EdgeS000G035082E0AtanDown ^ 2) 5 1 = q11EdgeS000G035082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge8 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (-50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-50758229191634874529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH6)) = q11EdgeS000G035082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E0AtanDown ^ 2) 5 0 q11EdgeS000G035082E0AtanH6 q11EdgeS000G035082E0AtanH5 q11EdgeS000G035082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2b8975384599a8c4 : q11EdgeS000G035082E0AtanH4 = N3.frac (830679676922332843739735) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanH4_exact : hsum (-q11EdgeS000G035082E0AtanDown ^ 2) 4 2 = q11EdgeS000G035082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge8 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (-50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E0AtanH4 = N3.frac (830679676922332843739735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2b8975384599a8c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50758229191634874529 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-50758229191634874529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH5) = N3.frac (-50758229191634874529) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-50758229191634874529 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830679676922332843739735 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH5)) = N3.frac (830679676922332843739735) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830679676922332843739735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830679676922332843739735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH5)) = q11EdgeS000G035082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E0AtanDown ^ 2) 4 1 q11EdgeS000G035082E0AtanH5 q11EdgeS000G035082E0AtanH4 q11EdgeS000G035082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d65fdc73d80b2fd : q11EdgeS000G035082E0AtanH3 = N3.frac (564894939505577714029578294523578589848570694399) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanH3_exact : hsum (-q11EdgeS000G035082E0AtanDown ^ 2) 3 3 = q11EdgeS000G035082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge8 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (-50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E0AtanH3 = N3.frac (564894939505577714029578294523578589848570694399) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4d65fdc73d80b2fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E0AtanH4 = N3.frac (830679676922332843739735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2b8975384599a8c4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-50758229191634874529 : Int) * (830679676922332843739735 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-42163829426056981357564196917354879856709815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH4) = N3.frac (-42163829426056981357564196917354879856709815) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-42163829426056981357564196917354879856709815 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564894939505577714029578294523578589848570694399 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH4)) = N3.frac (564894939505577714029578294523578589848570694399) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564894939505577714029578294523578589848570694399 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564894939505577714029578294523578589848570694399 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH4)) = q11EdgeS000G035082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E0AtanDown ^ 2) 3 2 q11EdgeS000G035082E0AtanH4 q11EdgeS000G035082E0AtanH3 q11EdgeS000G035082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10dc8e5a4332426a : q11EdgeS000G035082E0AtanH2 = N3.frac (298788523311323199887066721893020794272144464269496392382966136602991653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanH2_exact : hsum (-q11EdgeS000G035082E0AtanDown ^ 2) 2 4 = q11EdgeS000G035082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge8 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (-50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E0AtanH2 = N3.frac (298788523311323199887066721893020794272144464269496392382966136602991653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_10dc8e5a4332426a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E0AtanH3 = N3.frac (564894939505577714029578294523578589848570694399) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4d65fdc73d80b2fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-50758229191634874529 : Int) * (564894939505577714029578294523578589848570694399 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-28673066808618831240228278370574127428838617526695057502138768063071 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH3) = N3.frac (-28673066808618831240228278370574127428838617526695057502138768063071) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-28673066808618831240228278370574127428838617526695057502138768063071 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298788523311323199887066721893020794272144464269496392382966136602991653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH3)) = N3.frac (298788523311323199887066721893020794272144464269496392382966136602991653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298788523311323199887066721893020794272144464269496392382966136602991653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298788523311323199887066721893020794272144464269496392382966136602991653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH3)) = q11EdgeS000G035082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E0AtanDown ^ 2) 2 3 q11EdgeS000G035082E0AtanH3 q11EdgeS000G035082E0AtanH2 q11EdgeS000G035082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d8c1a1db05eb54f0 : q11EdgeS000G035082E0AtanH1 = N3.frac (37629258866315236591792525201981858335033888140636898169866580188411698620313629613560494202043) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanH1_exact : hsum (-q11EdgeS000G035082E0AtanDown ^ 2) 1 5 = q11EdgeS000G035082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge8 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (-50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E0AtanH1 = N3.frac (37629258866315236591792525201981858335033888140636898169866580188411698620313629613560494202043) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d8c1a1db05eb54f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E0AtanH2 = N3.frac (298788523311323199887066721893020794272144464269496392382966136602991653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_10dc8e5a4332426a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-50758229191634874529 : Int) * (298788523311323199887066721893020794272144464269496392382966136602991653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-15165976346066282448351119823450081197247774309603741889295315657267799312832716708689306437 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH2) = N3.frac (-15165976346066282448351119823450081197247774309603741889295315657267799312832716708689306437) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-15165976346066282448351119823450081197247774309603741889295315657267799312832716708689306437 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37629258866315236591792525201981858335033888140636898169866580188411698620313629613560494202043 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH2)) = N3.frac (37629258866315236591792525201981858335033888140636898169866580188411698620313629613560494202043) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37629258866315236591792525201981858335033888140636898169866580188411698620313629613560494202043 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37629258866315236591792525201981858335033888140636898169866580188411698620313629613560494202043 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH2)) = q11EdgeS000G035082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E0AtanDown ^ 2) 1 4 q11EdgeS000G035082E0AtanH2 q11EdgeS000G035082E0AtanH1 q11EdgeS000G035082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a85f3553f7fff5b : q11EdgeS000G035082E0AtanH0 = N3.frac (8531086972360831616942598656023831788085083963139001990145602548493383725171939216725756185931830828536978631870357093) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanH0_exact : hsum (-q11EdgeS000G035082E0AtanDown ^ 2) 0 6 = q11EdgeS000G035082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge8 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (-50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E0AtanH0 = N3.frac (8531086972360831616942598656023831788085083963139001990145602548493383725171939216725756185931830828536978631870357093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4a85f3553f7fff5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E0AtanH1 = N3.frac (37629258866315236591792525201981858335033888140636898169866580188411698620313629613560494202043) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d8c1a1db05eb54f0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-50758229191634874529 : Int) * (37629258866315236591792525201981858335033888140636898169866580188411698620313629613560494202043 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1909994545847787466580965663519576577497072621171303881949741863580395967925456308645849891683714925206742280462747 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH1) = N3.frac (-1909994545847787466580965663519576577497072621171303881949741863580395967925456308645849891683714925206742280462747) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1909994545847787466580965663519576577497072621171303881949741863580395967925456308645849891683714925206742280462747 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531086972360831616942598656023831788085083963139001990145602548493383725171939216725756185931830828536978631870357093 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH1)) = N3.frac (8531086972360831616942598656023831788085083963139001990145602548493383725171939216725756185931830828536978631870357093) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531086972360831616942598656023831788085083963139001990145602548493383725171939216725756185931830828536978631870357093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531086972360831616942598656023831788085083963139001990145602548493383725171939216725756185931830828536978631870357093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082E0AtanDown ^ 2)) * q11EdgeS000G035082E0AtanH1)) = q11EdgeS000G035082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E0AtanDown ^ 2) 0 5 q11EdgeS000G035082E0AtanH1 q11EdgeS000G035082E0AtanH0 q11EdgeS000G035082E0AtanH1_exact hBridge33
theorem q11EdgeS000G035082E0AtanP0_exact : (q11EdgeS000G035082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G035082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a87f0fb439acba4b : q11EdgeS000G035082E0AtanP1 = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanP1_exact : (q11EdgeS000G035082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G035082E0AtanP1 = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a87f0fb439acba4b
  have hBridge2 : q11EdgeS000G035082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge10 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (50758229191634874529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E0AtanP0 * (q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50758229191634874529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (50758229191634874529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E0AtanP0 * (q11EdgeS000G035082E0AtanDown ^ 2)) = q11EdgeS000G035082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0AtanDown ^ 2) 0 q11EdgeS000G035082E0AtanP0 q11EdgeS000G035082E0AtanP1 q11EdgeS000G035082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_84ed4bee71cac741 : q11EdgeS000G035082E0AtanP2 = N3.frac (2576397830670534728182423417745572971841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanP2_exact : (q11EdgeS000G035082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G035082E0AtanP2 = N3.frac (2576397830670534728182423417745572971841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_84ed4bee71cac741
  have hBridge2 : q11EdgeS000G035082E0AtanP1 = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a87f0fb439acba4b
  have hBridge3 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge10 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50758229191634874529 : Int) * (50758229191634874529 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2576397830670534728182423417745572971841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E0AtanP1 * (q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (2576397830670534728182423417745572971841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2576397830670534728182423417745572971841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2576397830670534728182423417745572971841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E0AtanP1 * (q11EdgeS000G035082E0AtanDown ^ 2)) = q11EdgeS000G035082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0AtanDown ^ 2) 1 q11EdgeS000G035082E0AtanP1 q11EdgeS000G035082E0AtanP2 q11EdgeS000G035082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_33e494629251b91a : q11EdgeS000G035082E0AtanP3 = N3.frac (130773391578005900302871912185468288523740258092963685137889) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanP3_exact : (q11EdgeS000G035082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G035082E0AtanP3 = N3.frac (130773391578005900302871912185468288523740258092963685137889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_33e494629251b91a
  have hBridge2 : q11EdgeS000G035082E0AtanP2 = N3.frac (2576397830670534728182423417745572971841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_84ed4bee71cac741
  have hBridge3 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge10 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2576397830670534728182423417745572971841 : Int) * (50758229191634874529 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (130773391578005900302871912185468288523740258092963685137889 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E0AtanP2 * (q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (130773391578005900302871912185468288523740258092963685137889) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130773391578005900302871912185468288523740258092963685137889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (130773391578005900302871912185468288523740258092963685137889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E0AtanP2 * (q11EdgeS000G035082E0AtanDown ^ 2)) = q11EdgeS000G035082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0AtanDown ^ 2) 2 q11EdgeS000G035082E0AtanP2 q11EdgeS000G035082E0AtanP3 q11EdgeS000G035082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_33868c55194fa2b2 : q11EdgeS000G035082E0AtanP4 = N3.frac (6637825781883837337707287896940431851146601605157089016344039057733820578929281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanP4_exact : (q11EdgeS000G035082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G035082E0AtanP4 = N3.frac (6637825781883837337707287896940431851146601605157089016344039057733820578929281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33868c55194fa2b2
  have hBridge2 : q11EdgeS000G035082E0AtanP3 = N3.frac (130773391578005900302871912185468288523740258092963685137889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_33e494629251b91a
  have hBridge3 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge10 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130773391578005900302871912185468288523740258092963685137889 : Int) * (50758229191634874529 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6637825781883837337707287896940431851146601605157089016344039057733820578929281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E0AtanP3 * (q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (6637825781883837337707287896940431851146601605157089016344039057733820578929281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6637825781883837337707287896940431851146601605157089016344039057733820578929281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6637825781883837337707287896940431851146601605157089016344039057733820578929281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E0AtanP3 * (q11EdgeS000G035082E0AtanDown ^ 2)) = q11EdgeS000G035082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0AtanDown ^ 2) 3 q11EdgeS000G035082E0AtanP3 q11EdgeS000G035082E0AtanP4 q11EdgeS000G035082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_24f65979f814fbe1 : q11EdgeS000G035082E0AtanP5 = N3.frac (336924282371002777842767343506412355918453057627885308654004230259371441116101113526259905599183649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanP5_exact : (q11EdgeS000G035082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G035082E0AtanP5 = N3.frac (336924282371002777842767343506412355918453057627885308654004230259371441116101113526259905599183649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_24f65979f814fbe1
  have hBridge2 : q11EdgeS000G035082E0AtanP4 = N3.frac (6637825781883837337707287896940431851146601605157089016344039057733820578929281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33868c55194fa2b2
  have hBridge3 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge10 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6637825781883837337707287896940431851146601605157089016344039057733820578929281 : Int) * (50758229191634874529 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (336924282371002777842767343506412355918453057627885308654004230259371441116101113526259905599183649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E0AtanP4 * (q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (336924282371002777842767343506412355918453057627885308654004230259371441116101113526259905599183649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336924282371002777842767343506412355918453057627885308654004230259371441116101113526259905599183649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (336924282371002777842767343506412355918453057627885308654004230259371441116101113526259905599183649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E0AtanP4 * (q11EdgeS000G035082E0AtanDown ^ 2)) = q11EdgeS000G035082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0AtanDown ^ 2) 4 q11EdgeS000G035082E0AtanP4 q11EdgeS000G035082E0AtanP5 q11EdgeS000G035082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_332ee2cd0911db49 : q11EdgeS000G035082E0AtanP6 = N3.frac (17101679944814464535319794775229322493128320358194441536691835981986443543420947152210846414203747625140564140943376321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanP6_exact : (q11EdgeS000G035082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G035082E0AtanP6 = N3.frac (17101679944814464535319794775229322493128320358194441536691835981986443543420947152210846414203747625140564140943376321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_332ee2cd0911db49
  have hBridge2 : q11EdgeS000G035082E0AtanP5 = N3.frac (336924282371002777842767343506412355918453057627885308654004230259371441116101113526259905599183649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_24f65979f814fbe1
  have hBridge3 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7124480977 : Int) * (7124480977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (50758229191634874529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E0AtanDown ^ 2) = (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanDown) := pow_two q11EdgeS000G035082E0AtanDown
  have hBridge10 : (q11EdgeS000G035082E0AtanDown ^ 2) = N3.frac (50758229191634874529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (336924282371002777842767343506412355918453057627885308654004230259371441116101113526259905599183649 : Int) * (50758229191634874529 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (17101679944814464535319794775229322493128320358194441536691835981986443543420947152210846414203747625140564140943376321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E0AtanP5 * (q11EdgeS000G035082E0AtanDown ^ 2)) = N3.frac (17101679944814464535319794775229322493128320358194441536691835981986443543420947152210846414203747625140564140943376321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17101679944814464535319794775229322493128320358194441536691835981986443543420947152210846414203747625140564140943376321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (17101679944814464535319794775229322493128320358194441536691835981986443543420947152210846414203747625140564140943376321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E0AtanP5 * (q11EdgeS000G035082E0AtanDown ^ 2)) = q11EdgeS000G035082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E0AtanDown ^ 2) 5 q11EdgeS000G035082E0AtanP5 q11EdgeS000G035082E0AtanP6 q11EdgeS000G035082E0AtanP5_exact hBridge19
def q11EdgeS000G035082E0AtanSeries : QI := ⟨((59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Rat) / (45045 * 2 ^ 494)), ((59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G035082E0AtanShifted : QI := ⟨((59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Rat) / (45045 * 2 ^ 494)), ((59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G035082E0AtanPositive : QI := ⟨((67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563 : Rat) / (859165191650390625 * 2 ^ 494)), ((67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G035082E0AtanValue : QI := ⟨((1698617281139 : Rat) / 1099511627776), ((1698617281141 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1fb0a8ce71308f8d : q11EdgeS000G035082E0AtanSeries.lo = N3.frac (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c17d147baed8e9ca : q11EdgeS000G035082E0AtanSeries.hi = N3.frac (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanSeries_exact : atser q11EdgeS000G035082E0AtanRatio = q11EdgeS000G035082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082E0AtanRatio q11EdgeS000G035082E0AtanDown q11EdgeS000G035082E0AtanUp q11EdgeS000G035082E0AtanH0 q11EdgeS000G035082E0AtanP6 q11EdgeS000G035082E0AtanSeries
    q11EdgeS000G035082E0AtanDown_exact q11EdgeS000G035082E0AtanUp_exact q11EdgeS000G035082E0AtanH0_exact q11EdgeS000G035082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E0AtanDown = N3.frac (7124480977) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G035082E0AtanUp = N3.frac (28497923909) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082E0AtanH0 = N3.frac (8531086972360831616942598656023831788085083963139001990145602548493383725171939216725756185931830828536978631870357093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4a85f3553f7fff5b
  have hBridge7 : q11EdgeS000G035082E0AtanP6 = N3.frac (17101679944814464535319794775229322493128320358194441536691835981986443543420947152210846414203747625140564140943376321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_332ee2cd0911db49
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7124480977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7124480977 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7124480977 : Int) * (8531086972360831616942598656023831788085083963139001990145602548493383725171939216725756185931830828536978631870357093 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (60779566847717269634807695025787556032860075952831588885557486816943832360348877003762930172611403756693853003815845039275519861 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanH0) = N3.frac (60779566847717269634807695025787556032860075952831588885557486816943832360348877003762930172611403756693853003815845039275519861) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7124480977 : Int) * (17101679944814464535319794775229322493128320358194441536691835981986443543420947152210846414203747625140564140943376321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (121840593441573062376327022487665298914890931611918124795299632964866531696987011489248498771063262557422876173199431433116745617 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanP6) = N3.frac (121840593441573062376327022487665298914890931611918124795299632964866531696987011489248498771063262557422876173199431433116745617) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (121840593441573062376327022487665298914890931611918124795299632964866531696987011489248498771063262557422876173199431433116745617 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (121840593441573062376327022487665298914890931611918124795299632964866531696987011489248498771063262557422876173199431433116745617 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanP6) / (13 : Rat)) = N3.frac (121840593441573062376327022487665298914890931611918124795299632964866531696987011489248498771063262557422876173199431433116745617) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((60779566847717269634807695025787556032860075952831588885557486816943832360348877003762930172611403756693853003815845039275519861 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (121840593441573062376327022487665298914890931611918124795299632964866531696987011489248498771063262557422876173199431433116745617 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanH0) - ((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanP6) / (13 : Rat))) = N3.frac (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((60779566847717269634807695025787556032860075952831588885557486816943832360348877003762930172611403756693853003815845039275519861 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (121840593441573062376327022487665298914890931611918124795299632964866531696987011489248498771063262557422876173199431433116745617 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (59700864979598979081428151098011378838365011096803979144297802010759131109455392567458795828711961027284296677220131966347686234343378266700243664544153 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanH0) + ((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanP6) / (13 : Rat))) = N3.frac (59700864979598979081428151098011378838365011096803979144297802010759131109455392567458795828711961027284296677220131966347686234343378266700243664544153) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28497923909 : Int) * 274877906944 - (7124480977 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G035082E0AtanUp - q11EdgeS000G035082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((59700864979598979081428151098011378838365011096803979144297802010759131109455392567458795828711961027284296677220131966347686234343378266700243664544153 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanH0) + ((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G035082E0AtanUp - q11EdgeS000G035082E0AtanDown)) = N3.frac (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082E0AtanSeries.lo = N3.frac (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fb0a8ce71308f8d
  have hBridge52 : q11EdgeS000G035082E0AtanSeries.hi = N3.frac (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c17d147baed8e9ca
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanH0) - ((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanP6) / (13 : Rat))) = q11EdgeS000G035082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanH0) + ((q11EdgeS000G035082E0AtanDown * q11EdgeS000G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G035082E0AtanUp - q11EdgeS000G035082E0AtanDown)) = q11EdgeS000G035082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f2473006365e2659 : q11EdgeS000G035082E0AtanShifted.lo = N3.frac (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa854c7f0d1e478b : q11EdgeS000G035082E0AtanShifted.hi = N3.frac (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanShifted_exact : atanS q11EdgeS000G035082E0AtanReduced = q11EdgeS000G035082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082E0AtanReduced q11EdgeS000G035082E0AtanRatio q11EdgeS000G035082E0AtanIndex q11EdgeS000G035082E0AtanSeries q11EdgeS000G035082E0AtanShifted
    q11EdgeS000G035082E0AtanIndex_exact q11EdgeS000G035082E0AtanRatio_exact q11EdgeS000G035082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E0AtanSeries.lo = N3.frac (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fb0a8ce71308f8d
  have hBridge5 : q11EdgeS000G035082E0AtanSeries.hi = N3.frac (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c17d147baed8e9ca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082E0AtanSeries.lo) = N3.frac (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082E0AtanSeries.hi) = N3.frac (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082E0AtanShifted.lo = N3.frac (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f2473006365e2659
  have hBridge17 : q11EdgeS000G035082E0AtanShifted.hi = N3.frac (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa854c7f0d1e478b
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082E0AtanSeries.lo) = q11EdgeS000G035082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082E0AtanSeries.hi) = q11EdgeS000G035082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_24af8f1b121b690e : q11EdgeS000G035082E0AtanPositive.lo = N3.frac (67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06fbecac4bf70c13 : q11EdgeS000G035082E0AtanPositive.hi = N3.frac (67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E0AtanPositive_exact : atanP q11EdgeS000G035082E0AtanMagnitude = q11EdgeS000G035082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082E0AtanMagnitude q11EdgeS000G035082E0AtanReduced q11EdgeS000G035082E0AtanShifted q11EdgeS000G035082E0AtanPositive
    q11EdgeS000G035082E0AtanReduced_exact q11EdgeS000G035082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E0AtanMagnitude = N3.frac (120314429538357826129) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (120314429538357826129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117196034633357826128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082E0AtanShifted.lo = N3.frac (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f2473006365e2659
  have hBridge24 : q11EdgeS000G035082E0AtanShifted.hi = N3.frac (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa854c7f0d1e478b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (59700864981694367902925470290638213457649181608801404750196057500383433574869273958375148433910570683565991385103943024635958873384406499043344284033433 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082E0AtanShifted.hi) = N3.frac (67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (59700864979598979080583795785461277516097064830964458622817607854688538504623966111012270764051841037663804580736663556824745702463106206868744617418343 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082E0AtanShifted.lo) = N3.frac (67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082E0AtanPositive.lo = N3.frac (67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24af8f1b121b690e
  have hBridge46 : q11EdgeS000G035082E0AtanPositive.hi = N3.frac (67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06fbecac4bf70c13
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082E0AtanShifted.hi) = q11EdgeS000G035082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082E0AtanShifted.lo) = q11EdgeS000G035082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082E0AtanValue_exact : atanI q11EdgeS000G035082E0AtanArgument = q11EdgeS000G035082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082E0AtanArgument q11EdgeS000G035082E0AtanMagnitude q11EdgeS000G035082E0AtanPositive q11EdgeS000G035082E0AtanValue
    q11EdgeS000G035082E0AtanMagnitude_exact q11EdgeS000G035082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E0AtanArgument = N3.frac (120314429538357826129) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (120314429538357826129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120314429538357826129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082E0AtanPositive.lo = N3.frac (67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24af8f1b121b690e
  have hBridge10 : q11EdgeS000G035082E0AtanPositive.hi = N3.frac (67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06fbecac4bf70c13
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698617281139 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40444739155435273963226308073331783573127210382520277511935490609704027965205395549103083704985468982582188396021248134940736384228009829942837062811384978296052645888 rfl
  have hInt13 : (67887566812567868755442636066691022785903448020325891874690436001629123626069838700518026941188751754498048070470058497943160172313666027227718736412528076599493383563 : Int) * 1099511627776 < ((1698617281139 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3498749422372185431331206681678584002637040660087105453830361029772493902024711437871662673919217217697312889092427280160968010919971673688988242788615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G035082E0AtanPositive.lo) = N3.frac (1698617281139) 1099511627776 := root129_rdn_cert (1698617281139 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698617281141 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40444739414724571569182723495425246463778967314075812215286788713601514618081569166989252697727582498198441775818779978882605156708426187228357291306226466087675887615 rfl
  have hInt17 : (67887566812607835125717393382801971245091508817555170132540312280907080872286098299432017172096609626734217784808721017914955879173371754236367053054846086229468916341 : Int) * 1099511627776 ≤ (1698617281141 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3498749163082887825374791259585121111985283728531570750479062925875007249148537819985493681177103702081059509294895436219099238439555316403468014293773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G035082E0AtanPositive.hi) = N3.frac (1698617281141) 1099511627776 := root129_rup_cert (1698617281141 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082E0AtanValue.lo = N3.frac (1698617281139) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G035082E0AtanValue.hi = N3.frac (1698617281141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698617281139 : Int) * 1099511627776 = (1698617281139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082E0AtanPositive.lo) = q11EdgeS000G035082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698617281141 : Int) * 1099511627776 = (1698617281141 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082E0AtanPositive.hi) = q11EdgeS000G035082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082E0 : EV := ⟨⟨((-217527004237 : Rat) / 1099511627776), ((-217527003975 : Rat) / 1099511627776)⟩, ⟨((1930038443595 : Rat) / 2199023255552), ((482509610953 : Rat) / 549755813888)⟩, ⟨((1698617281139 : Rat) / 1099511627776), ((1698617281141 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G035082E0AtU_exact : edge q11EdgeS000G035082E0U q11EdgeS000G035082Y = q11EdgeS000G035082E0 := by
  refine q11Edge082_exact q11EdgeS000G035082E0U q11EdgeS000G035082Y q11EdgeS000G035082E0LogArgument q11EdgeS000G035082E0AtanArgument q11EdgeS000G035082E0LogValue q11EdgeS000G035082E0AtanValue q11EdgeS000G035082E0
    q11EdgeS000G035082E0LogArgument_exact q11EdgeS000G035082E0AtanArgument_exact q11EdgeS000G035082E0LogValue_exact q11EdgeS000G035082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E0U = N3.frac (120314429538357826129) (50037086961665605000) := rfl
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
  have hInt17 : 0 < (50037086961665605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50037086961665604999 rfl
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (120314429538357826129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120314429538357826129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082E0LogValue.lo = N3.frac (1930038443595) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082E0LogValue.hi = N3.frac (482509610953) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930038443595 : Int) * (2199023255552 : Int) = (1930038443595 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.lo) = N3.frac (1930038443595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482509610953 : Int) * (549755813888 : Int) = (482509610953 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.hi) = N3.frac (482509610953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082E0AtanValue.lo = N3.frac (1698617281139) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G035082E0AtanValue.hi = N3.frac (1698617281141) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930038443595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268984811957 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268984811957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (120314429538357826129 : Int) * (-268984811957 : Int) * (110032717868780430931483688960000 : Int) = (-32362754205088906179888366224453 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.lo) - (1 : Rat))) = N3.frac (-32362754205088906179888366224453) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3243889088112630628876288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (1698617281139 : Int) * (3243889088112630628876288 : Int) = (312320723764670412546875 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082E0AtanValue.lo) = N3.frac (312320723764670412546875) (3243889088112630628876288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3243889088112630628876288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32362754205088906179888366224453 : Int) * 3243889088112630628876288 + (312320723764670412546875 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (-21768835254991285786298366224453 : Int) * 110032717868780430931483688960000 * 3243889088112630628876288 := rfl
  have hBridge57 : ((q11EdgeS000G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E0AtanValue.lo)) = N3.frac (-21768835254991285786298366224453) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482509610953 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67246202935 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67246202935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5501635893439021546574184448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (120314429538357826129 : Int) * (-67246202935 : Int) * (5501635893439021546574184448000 : Int) = (-1618137708949033748503235897723 : Int) * 50037086961665605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1618137708949033748503235897723) (5501635893439021546574184448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (1698617281141 : Int) * (171926121669969423330443264 : Int) = (16552998359547021833140625 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082E0AtanValue.hi) = N3.frac (16552998359547021833140625) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5501635893439021546574184448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5501635893439021546574184448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1618137708949033748503235897723 : Int) * 171926121669969423330443264 + (16552998359547021833140625 : Int) * 5501635893439021546574184448000) * (5501635893439021546574184448000 : Int) = (-1088441761443529049842735897723 : Int) * 5501635893439021546574184448000 * 171926121669969423330443264 := rfl
  have hBridge77 : ((q11EdgeS000G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E0AtanValue.hi)) = N3.frac (-1088441761443529049842735897723) (5501635893439021546574184448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-217527004237 : Int) * 110032717868780430931483688960000 ≤ (-21768835254991285786298366224453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47781745667409540040612718313472 rfl
  have hInt80 : (-21768835254991285786298366224453 : Int) * 1099511627776 < ((-217527004237 : Int)+1) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62250972201370890890870970646527 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E0AtanValue.lo))) = N3.frac (-217527004237) 1099511627776 := root129_rdn_cert (-217527004237 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5501635893439021546574184448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-217527003975 : Int)-1) * 5501635893439021546574184448000 < (-1088441761443529049842735897723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2463051180663105884368983293951 rfl
  have hInt84 : (-1088441761443529049842735897723 : Int) * 1099511627776 ≤ (-217527003975 : Int) * 5501635893439021546574184448000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3038584712775915662205201154048 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E0AtanValue.hi))) = N3.frac (-217527003975) 1099511627776 := root129_rup_cert (-217527003975 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082E0.g.lo = N3.frac (-217527004237) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-217527004237 : Int) * 1099511627776 = (-217527004237 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E0AtanValue.lo))) = q11EdgeS000G035082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082E0.g.hi = N3.frac (-217527003975) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-217527003975 : Int) * 1099511627776 = (-217527003975 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E0AtanValue.hi))) = q11EdgeS000G035082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082E0.l.lo = N3.frac (1930038443595) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930038443595 : Int) * 2199023255552 = (1930038443595 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.lo) = q11EdgeS000G035082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082E0.l.hi = N3.frac (482509610953) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482509610953 : Int) * 549755813888 = (482509610953 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E0LogValue.hi) = q11EdgeS000G035082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082E0.a.lo = N3.frac (1698617281139) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698617281139 : Int) * 1099511627776 = (1698617281139 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G035082E0AtanValue.lo = q11EdgeS000G035082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082E0.a.hi = N3.frac (1698617281141) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698617281141 : Int) * 1099511627776 = (1698617281141 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G035082E0AtanValue.hi = q11EdgeS000G035082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082E0_exact : edge (q11EdgeS000G035082X) q11EdgeS000G035082Y = q11EdgeS000G035082E0 := by
  rw [q11EdgeS000G035082E0U_exact]
  exact q11EdgeS000G035082E0AtU_exact

end Li2Lean.P0.Q11Data
end
