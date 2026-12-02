/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G037.Coordinates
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
def q11EdgeS003G037082F04U : Rat := ((35725391512513420084501 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082F04LogArgument : Rat := ((1283497336860638507649130796494193013980419001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082F04AtanArgument : Rat := ((35725391512513420084501 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082F04U_exact : q11EdgeS003G037082X + frequencyEdge 4 = q11EdgeS003G037082F04U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 2 + (9 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (35725391512513420084501 : Int) * 5274355490485406245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G037082X + frequencyEdge 4) = N3.frac (35725391512513420084501) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082F04U = N3.frac (35725391512513420084501) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35725391512513420084501 : Int) * 5274355490485406245000 = (35725391512513420084501 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X + frequencyEdge 4) = q11EdgeS003G037082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082F04LogArgument_exact : q11EdgeS003G037082F04U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082F04LogArgument := by
  have hBridge1 : q11EdgeS003G037082F04U = N3.frac (35725391512513420084501) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35725391512513420084501 : Int) * (35725391512513420084501 : Int) * (27818825840013550286627689322685000025000000 : Int) = (1276303598722365913202108296494193013980419001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082F04U * q11EdgeS003G037082F04U) = N3.frac (1276303598722365913202108296494193013980419001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04U ^ 2) = (q11EdgeS003G037082F04U * q11EdgeS003G037082F04U) := pow_two q11EdgeS003G037082F04U
  have hBridge8 : (q11EdgeS003G037082F04U ^ 2) = N3.frac (1276303598722365913202108296494193013980419001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt10 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536422898030000000 : Int) * (536422898030000000 : Int) * (1112753033600542011465107572907400001 : Int) = (287749525530903777880900000000000000 : Int) * 1054871098097081249 * 1054871098097081249 := rfl
  have hBridge14 : (q11EdgeS003G037082Y * q11EdgeS003G037082Y) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G037082Y ^ 2) = (q11EdgeS003G037082Y * q11EdgeS003G037082Y) := pow_two q11EdgeS003G037082Y
  have hBridge16 : (q11EdgeS003G037082Y ^ 2) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := hBridge15.trans hBridge14
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1276303598722365913202108296494193013980419001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (1283497336860638507649130796494193013980419001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082F04U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (1283497336860638507649130796494193013980419001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082F04LogArgument = N3.frac (1283497336860638507649130796494193013980419001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1283497336860638507649130796494193013980419001 : Int) * 27818825840013550286627689322685000025000000 = (1283497336860638507649130796494193013980419001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082F04U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082F04AtanArgument_exact : q11EdgeS003G037082F04U / q11EdgeS003G037082Y = q11EdgeS003G037082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G037082F04U = N3.frac (35725391512513420084501) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35725391512513420084501 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (35725391512513420084501 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082F04U / q11EdgeS003G037082Y) = N3.frac (35725391512513420084501) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082F04AtanArgument = N3.frac (35725391512513420084501) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35725391512513420084501 : Int) * 2682114490150000000000 = (35725391512513420084501 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082F04U / q11EdgeS003G037082Y) = q11EdgeS003G037082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082F04LogK : Int := 6
def q11EdgeS003G037082F04LogDown : Rat := ((792640080213 : Rat) / 1099511627776)
def q11EdgeS003G037082F04LogUp : Rat := ((396320040107 : Rat) / 549755813888)
def q11EdgeS003G037082F04LogY : Rat := ((-306871547563 : Rat) / 1892151707989)
theorem q11EdgeS003G037082F04LogK_exact : logRed q11EdgeS003G037082F04LogArgument = q11EdgeS003G037082F04LogK := by
  have hBridge1 : q11EdgeS003G037082F04LogArgument = N3.frac (1283497336860638507649130796494193013980419001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4729665930226034415150072279224249369418999 : Int) * 1283497336860638507649130796494193013980419001 + (218216026103949065445446715856998371662585678 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082F04LogArgument.num = (1283497336860638507649130796494193013980419001 : Int) ∧ q11EdgeS003G037082F04LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (-4729665930226034415150072279224249369418999) (218216026103949065445446715856998371662585678) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1283497336860638507649130796494193013980419001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1283497336860638507649130796494193013980419001 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1283497336860638507649130796494193013980419001 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (890202426880433609172086058325920000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1283497336860638507649130796494193013980419001 : Int) * 1 * (890202426880433609172086058325920000800000000 : Int) = (1283497336860638507649130796494193013980419001 : Int) * 27818825840013550286627689322685000025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082F04LogArgument / pow2z (5 : Int)) = N3.frac (1283497336860638507649130796494193013980419001) (890202426880433609172086058325920000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (890202426880433609172086058325920000800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 890202426880433609172086058325920000799999999 rfl
  have hInt41 : (4 : Int) * 890202426880433609172086058325920000800000000 < (1283497336860638507649130796494193013980419001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289682303060181086259048156178899038741257002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G037082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G037082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1283497336860638507649130796494193013980419001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G037082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G037082F04LogDown_exact : rdn (q11EdgeS003G037082F04LogArgument / pow2z q11EdgeS003G037082F04LogK) = q11EdgeS003G037082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F04LogArgument = N3.frac (1283497336860638507649130796494193013980419001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1780404853760867218344172116651840001600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1283497336860638507649130796494193013980419001 : Int) * 1 * (1780404853760867218344172116651840001600000000 : Int) = (1283497336860638507649130796494193013980419001 : Int) * 27818825840013550286627689322685000025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F04LogArgument / pow2z q11EdgeS003G037082F04LogK) = N3.frac (1283497336860638507649130796494193013980419001) (1780404853760867218344172116651840001600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1780404853760867218344172116651840001600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792640080213 : Int) * 1780404853760867218344172116651840001600000000 ≤ (1283497336860638507649130796494193013980419001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173324539236457540869103070871972439229771776 rfl
  have hInt18 : (1283497336860638507649130796494193013980419001 : Int) * 1099511627776 < ((792640080213 : Int)+1) * 1780404853760867218344172116651840001600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607080314524409677475069045779867562370228223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082F04LogArgument / pow2z q11EdgeS003G037082F04LogK)) = N3.frac (792640080213) 1099511627776 := root129_rdn_cert (792640080213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F04LogDown = N3.frac (792640080213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792640080213 : Int) * 1099511627776 = (792640080213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082F04LogArgument / pow2z q11EdgeS003G037082F04LogK)) = q11EdgeS003G037082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F04LogUp_exact : rup (q11EdgeS003G037082F04LogArgument / pow2z q11EdgeS003G037082F04LogK) = q11EdgeS003G037082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F04LogArgument = N3.frac (1283497336860638507649130796494193013980419001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1780404853760867218344172116651840001600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1283497336860638507649130796494193013980419001 : Int) * 1 * (1780404853760867218344172116651840001600000000 : Int) = (1283497336860638507649130796494193013980419001 : Int) * 27818825840013550286627689322685000025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F04LogArgument / pow2z q11EdgeS003G037082F04LogK) = N3.frac (1283497336860638507649130796494193013980419001) (1780404853760867218344172116651840001600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1780404853760867218344172116651840001600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792640080214 : Int)-1) * 1780404853760867218344172116651840001600000000 < (1283497336860638507649130796494193013980419001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1173324539236457540869103070871972439229771775 rfl
  have hInt18 : (1283497336860638507649130796494193013980419001 : Int) * 1099511627776 ≤ (792640080214 : Int) * 1780404853760867218344172116651840001600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 607080314524409677475069045779867562370228224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082F04LogArgument / pow2z q11EdgeS003G037082F04LogK)) = N3.frac (792640080214) 1099511627776 := root129_rup_cert (792640080214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F04LogUp = N3.frac (396320040107) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792640080214 : Int) * 549755813888 = (396320040107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082F04LogArgument / pow2z q11EdgeS003G037082F04LogK)) = q11EdgeS003G037082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F04LogY_exact : logCoordinate q11EdgeS003G037082F04LogDown = q11EdgeS003G037082F04LogY := by
  have hBridge1 : q11EdgeS003G037082F04LogDown = N3.frac (792640080213) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((792640080213 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306871547563 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082F04LogDown - (1 : Rat)) = N3.frac (-306871547563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((792640080213 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892151707989 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082F04LogDown + (1 : Rat)) = N3.frac (1892151707989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306871547563 : Int) * 1099511627776 * (1892151707989 : Int) = (-306871547563 : Int) * 1099511627776 * (1892151707989 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082F04LogDown - (1 : Rat)) / (q11EdgeS003G037082F04LogDown + (1 : Rat))) = N3.frac (-306871547563) (1892151707989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082F04LogDown = ((q11EdgeS003G037082F04LogDown - (1 : Rat)) / (q11EdgeS003G037082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082F04LogDown = N3.frac (-306871547563) (1892151707989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt23 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306871547563 : Int) * 1892151707989 = (-306871547563 : Int) * 1892151707989 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082F04LogDown = q11EdgeS003G037082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082F04LogH0 : Rat := ((293776171933788610681668337849241153672876135747818491830342826261202605400417226394051055416808066994718229298508958626155284 : Rat) / 291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495)
def q11EdgeS003G037082F04LogH1 : Rat := ((27546177455784740846191187024036039418011414841316763899598996542062475189849905156492775469191647781 : Rat) / 81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095)
def q11EdgeS003G037082F04LogH2 : Rat := ((4630436622396731503904962711812307372313031709633698290256774286327236693664 : Rat) / 22716474079264991563033711515868794015131095998357146711152080842780506162695)
def q11EdgeS003G037082F04LogH3 : Rat := ((1295511724592220256915980268606343039766335186554175 : Rat) / 8882946593671068782645470335053567338140249641490213)
def q11EdgeS003G037082F04LogH4 : Rat := ((40230150266835984331816052 : Rat) / 354443570518523302715987979)
def q11EdgeS003G037082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F04LogP1 : Rat := ((94170146703710571238969 : Rat) / 3580238086045689926424121)
def q11EdgeS003G037082F04LogP2 : Rat := ((8868016530198370965842791312424063939704182961 : Rat) / 12818104752772105025462439155921453590389970622641)
def q11EdgeS003G037082F04LogP3 : Rat := ((835102417619710981038092088786532397151541532536488604180949629007209 : Rat) / 45891866826797962753603457607815745485113325249206356992226425945011123561)
def q11EdgeS003G037082F04LogP4 : Rat := ((78641717179871554908371228519923388651735888918763807989430439454135902585932560400562727521 : Rat) / 164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881)
def q11EdgeS003G037082F04LogP5 : Rat := ((7405702043860220306829189335905044924774048625465324732813156513644663194836153765337191684840491797482398923965849 : Rat) / 588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601)
def q11EdgeS003G037082F04LogP6 : Rat := ((697396047914286165596745444847618136242045688276459432862724374017960917783429473010238616847451096505137825561909692930318572750973969681 : Rat) / 2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721)
theorem q11EdgeS003G037082F04LogH6_exact : hsum (q11EdgeS003G037082F04LogY ^ 2) 6 0 = q11EdgeS003G037082F04LogH6 := by
  have hBridge1 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt2 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge6 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge8 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082F04LogH5_exact : hsum (q11EdgeS003G037082F04LogY ^ 2) 5 1 = q11EdgeS003G037082F04LogH5 := by
  have hBridge1 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt2 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge6 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge8 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94170146703710571238969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3580238086045689926424121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH6)) = q11EdgeS003G037082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 5 0 q11EdgeS003G037082F04LogH6 q11EdgeS003G037082F04LogH5 q11EdgeS003G037082F04LogH6_exact hBridge32
theorem q11EdgeS003G037082F04LogH4_exact : hsum (q11EdgeS003G037082F04LogY ^ 2) 4 2 = q11EdgeS003G037082F04LogH4 := by
  have hBridge1 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt2 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge6 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge8 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F04LogH4 = N3.frac (40230150266835984331816052) (354443570518523302715987979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39382618946502589190665331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94170146703710571238969 : Int) * (1 : Int) * (39382618946502589190665331 : Int) = (94170146703710571238969 : Int) * 3580238086045689926424121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH5) = N3.frac (94170146703710571238969) (39382618946502589190665331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39382618946502589190665331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354443570518523302715987979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39382618946502589190665331 + (94170146703710571238969 : Int) * 9) * (354443570518523302715987979 : Int) = (40230150266835984331816052 : Int) * 9 * 39382618946502589190665331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH5)) = N3.frac (40230150266835984331816052) (354443570518523302715987979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354443570518523302715987979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354443570518523302715987979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40230150266835984331816052 : Int) * 354443570518523302715987979 = (40230150266835984331816052 : Int) * 354443570518523302715987979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH5)) = q11EdgeS003G037082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 4 1 q11EdgeS003G037082F04LogH5 q11EdgeS003G037082F04LogH4 q11EdgeS003G037082F04LogH5_exact hBridge32
theorem q11EdgeS003G037082F04LogH3_exact : hsum (q11EdgeS003G037082F04LogY ^ 2) 3 3 = q11EdgeS003G037082F04LogH3 := by
  have hBridge1 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt2 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge6 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge8 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F04LogH3 = N3.frac (1295511724592220256915980268606343039766335186554175) (8882946593671068782645470335053567338140249641490213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F04LogH4 = N3.frac (40230150266835984331816052) (354443570518523302715987979) := rfl
  have hInt19 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354443570518523302715987979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1268992370524438397520781476436223905448607091641459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94170146703710571238969 : Int) * (40230150266835984331816052 : Int) * (1268992370524438397520781476436223905448607091641459 : Int) = (3788479152540265627885541738588447759675442130388 : Int) * 3580238086045689926424121 * 354443570518523302715987979 := rfl
  have hBridge23 : ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH4) = N3.frac (3788479152540265627885541738588447759675442130388) (1268992370524438397520781476436223905448607091641459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1268992370524438397520781476436223905448607091641459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8882946593671068782645470335053567338140249641490213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1268992370524438397520781476436223905448607091641459 + (3788479152540265627885541738588447759675442130388 : Int) * 7) * (8882946593671068782645470335053567338140249641490213 : Int) = (1295511724592220256915980268606343039766335186554175 : Int) * 7 * 1268992370524438397520781476436223905448607091641459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH4)) = N3.frac (1295511724592220256915980268606343039766335186554175) (8882946593671068782645470335053567338140249641490213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8882946593671068782645470335053567338140249641490213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8882946593671068782645470335053567338140249641490213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1295511724592220256915980268606343039766335186554175 : Int) * 8882946593671068782645470335053567338140249641490213 = (1295511724592220256915980268606343039766335186554175 : Int) * 8882946593671068782645470335053567338140249641490213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH4)) = q11EdgeS003G037082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 3 2 q11EdgeS003G037082F04LogH4 q11EdgeS003G037082F04LogH3 q11EdgeS003G037082F04LogH4_exact hBridge32
theorem q11EdgeS003G037082F04LogH2_exact : hsum (q11EdgeS003G037082F04LogY ^ 2) 2 4 = q11EdgeS003G037082F04LogH2 := by
  have hBridge1 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt2 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge6 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge8 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F04LogH2 = N3.frac (4630436622396731503904962711812307372313031709633698290256774286327236693664) (22716474079264991563033711515868794015131095998357146711152080842780506162695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F04LogH3 = N3.frac (1295511724592220256915980268606343039766335186554175) (8882946593671068782645470335053567338140249641490213) := rfl
  have hInt19 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8882946593671068782645470335053567338140249641490213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4543294815852998312606742303173758803026219199671429342230416168556101232539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94170146703710571238969 : Int) * (1295511724592220256915980268606343039766335186554175 : Int) * (4543294815852998312606742303173758803026219199671429342230416168556101232539 : Int) = (17428361308746638259644081727709713857362501992453789605271623554227092225 : Int) * 3580238086045689926424121 * 8882946593671068782645470335053567338140249641490213 := rfl
  have hBridge23 : ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH3) = N3.frac (17428361308746638259644081727709713857362501992453789605271623554227092225) (4543294815852998312606742303173758803026219199671429342230416168556101232539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4543294815852998312606742303173758803026219199671429342230416168556101232539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22716474079264991563033711515868794015131095998357146711152080842780506162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4543294815852998312606742303173758803026219199671429342230416168556101232539 + (17428361308746638259644081727709713857362501992453789605271623554227092225 : Int) * 5) * (22716474079264991563033711515868794015131095998357146711152080842780506162695 : Int) = (4630436622396731503904962711812307372313031709633698290256774286327236693664 : Int) * 5 * 4543294815852998312606742303173758803026219199671429342230416168556101232539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH3)) = N3.frac (4630436622396731503904962711812307372313031709633698290256774286327236693664) (22716474079264991563033711515868794015131095998357146711152080842780506162695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22716474079264991563033711515868794015131095998357146711152080842780506162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22716474079264991563033711515868794015131095998357146711152080842780506162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4630436622396731503904962711812307372313031709633698290256774286327236693664 : Int) * 22716474079264991563033711515868794015131095998357146711152080842780506162695 = (4630436622396731503904962711812307372313031709633698290256774286327236693664 : Int) * 22716474079264991563033711515868794015131095998357146711152080842780506162695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH3)) = q11EdgeS003G037082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 2 3 q11EdgeS003G037082F04LogH3 q11EdgeS003G037082F04LogH2 q11EdgeS003G037082F04LogH3_exact hBridge32
theorem q11EdgeS003G037082F04LogH1_exact : hsum (q11EdgeS003G037082F04LogY ^ 2) 1 5 = q11EdgeS003G037082F04LogH1 := by
  have hBridge1 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt2 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge6 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge8 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F04LogH1 = N3.frac (27546177455784740846191187024036039418011414841316763899598996542062475189849905156492775469191647781) (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F04LogH2 = N3.frac (4630436622396731503904962711812307372313031709633698290256774286327236693664) (22716474079264991563033711515868794015131095998357146711152080842780506162695) := rfl
  have hInt19 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22716474079264991563033711515868794015131095998357146711152080842780506162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94170146703710571238969 : Int) * (4630436622396731503904962711812307372313031709633698290256774286327236693664 : Int) * (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 : Int) = (436048896033334276278176033060095480267406853875823390095139711330255299592724475923778947592192416 : Int) * 3580238086045689926424121 * 22716474079264991563033711515868794015131095998357146711152080842780506162695 := rfl
  have hBridge23 : ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH2) = N3.frac (436048896033334276278176033060095480267406853875823390095139711330255299592724475923778947592192416) (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 + (436048896033334276278176033060095480267406853875823390095139711330255299592724475923778947592192416 : Int) * 3) * (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 : Int) = (27546177455784740846191187024036039418011414841316763899598996542062475189849905156492775469191647781 : Int) * 3 * 81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH2)) = N3.frac (27546177455784740846191187024036039418011414841316763899598996542062475189849905156492775469191647781) (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27546177455784740846191187024036039418011414841316763899598996542062475189849905156492775469191647781 : Int) * 81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 = (27546177455784740846191187024036039418011414841316763899598996542062475189849905156492775469191647781 : Int) * 81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH2)) = q11EdgeS003G037082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 1 4 q11EdgeS003G037082F04LogH2 q11EdgeS003G037082F04LogH1 q11EdgeS003G037082F04LogH2_exact hBridge32
theorem q11EdgeS003G037082F04LogH0_exact : hsum (q11EdgeS003G037082F04LogY ^ 2) 0 6 = q11EdgeS003G037082F04LogH0 := by
  have hBridge1 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt2 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge6 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge8 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F04LogH0 = N3.frac (293776171933788610681668337849241153672876135747818491830342826261202605400417226394051055416808066994718229298508958626155284) (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F04LogH1 = N3.frac (27546177455784740846191187024036039418011414841316763899598996542062475189849905156492775469191647781) (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095) := rfl
  have hInt19 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94170146703710571238969 : Int) * (27546177455784740846191187024036039418011414841316763899598996542062475189849905156492775469191647781 : Int) * (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 : Int) = (2594027572137693862918277340358426472381543760647555214856430954693140709714625824855815309493613341658915455495651829577789 : Int) * 3580238086045689926424121 * 81330385679254219709739032972927831813232023962322821528511570492196659670771542041706989564798366095 := rfl
  have hBridge23 : ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH1) = N3.frac (2594027572137693862918277340358426472381543760647555214856430954693140709714625824855815309493613341658915455495651829577789) (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 + (2594027572137693862918277340358426472381543760647555214856430954693140709714625824855815309493613341658915455495651829577789 : Int) * 1) * (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 : Int) = (293776171933788610681668337849241153672876135747818491830342826261202605400417226394051055416808066994718229298508958626155284 : Int) * 1 * 291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH1)) = N3.frac (293776171933788610681668337849241153672876135747818491830342826261202605400417226394051055416808066994718229298508958626155284) (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (293776171933788610681668337849241153672876135747818491830342826261202605400417226394051055416808066994718229298508958626155284 : Int) * 291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 = (293776171933788610681668337849241153672876135747818491830342826261202605400417226394051055416808066994718229298508958626155284 : Int) * 291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F04LogY ^ 2) * q11EdgeS003G037082F04LogH1)) = q11EdgeS003G037082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 0 5 q11EdgeS003G037082F04LogH1 q11EdgeS003G037082F04LogH0 q11EdgeS003G037082F04LogH1_exact hBridge32
theorem q11EdgeS003G037082F04LogP0_exact : (q11EdgeS003G037082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F04LogP0 := by
  have hBridge1 : q11EdgeS003G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082F04LogP1_exact : (q11EdgeS003G037082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F04LogP1 := by
  have hBridge1 : q11EdgeS003G037082F04LogP1 = N3.frac (94170146703710571238969) (3580238086045689926424121) := rfl
  have hBridge2 : q11EdgeS003G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt4 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge8 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge10 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94170146703710571238969 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1 * 3580238086045689926424121 := rfl
  have hBridge15 : (q11EdgeS003G037082F04LogP0 * (q11EdgeS003G037082F04LogY ^ 2)) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94170146703710571238969 : Int) * 3580238086045689926424121 = (94170146703710571238969 : Int) * 3580238086045689926424121 := rfl
  have hBridge19 : (q11EdgeS003G037082F04LogP0 * (q11EdgeS003G037082F04LogY ^ 2)) = q11EdgeS003G037082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 0 q11EdgeS003G037082F04LogP0 q11EdgeS003G037082F04LogP1 q11EdgeS003G037082F04LogP0_exact hBridge19
theorem q11EdgeS003G037082F04LogP2_exact : (q11EdgeS003G037082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F04LogP2 := by
  have hBridge1 : q11EdgeS003G037082F04LogP2 = N3.frac (8868016530198370965842791312424063939704182961) (12818104752772105025462439155921453590389970622641) := rfl
  have hBridge2 : q11EdgeS003G037082F04LogP1 = N3.frac (94170146703710571238969) (3580238086045689926424121) := rfl
  have hBridge3 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt4 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge8 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge10 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge9.trans hBridge8
  have hInt11 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12818104752772105025462439155921453590389970622641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94170146703710571238969 : Int) * (94170146703710571238969 : Int) * (12818104752772105025462439155921453590389970622641 : Int) = (8868016530198370965842791312424063939704182961 : Int) * 3580238086045689926424121 * 3580238086045689926424121 := rfl
  have hBridge15 : (q11EdgeS003G037082F04LogP1 * (q11EdgeS003G037082F04LogY ^ 2)) = N3.frac (8868016530198370965842791312424063939704182961) (12818104752772105025462439155921453590389970622641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12818104752772105025462439155921453590389970622641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12818104752772105025462439155921453590389970622641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8868016530198370965842791312424063939704182961 : Int) * 12818104752772105025462439155921453590389970622641 = (8868016530198370965842791312424063939704182961 : Int) * 12818104752772105025462439155921453590389970622641 := rfl
  have hBridge19 : (q11EdgeS003G037082F04LogP1 * (q11EdgeS003G037082F04LogY ^ 2)) = q11EdgeS003G037082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 1 q11EdgeS003G037082F04LogP1 q11EdgeS003G037082F04LogP2 q11EdgeS003G037082F04LogP1_exact hBridge19
theorem q11EdgeS003G037082F04LogP3_exact : (q11EdgeS003G037082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F04LogP3 := by
  have hBridge1 : q11EdgeS003G037082F04LogP3 = N3.frac (835102417619710981038092088786532397151541532536488604180949629007209) (45891866826797962753603457607815745485113325249206356992226425945011123561) := rfl
  have hBridge2 : q11EdgeS003G037082F04LogP2 = N3.frac (8868016530198370965842791312424063939704182961) (12818104752772105025462439155921453590389970622641) := rfl
  have hBridge3 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt4 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge8 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge10 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge9.trans hBridge8
  have hInt11 : (12818104752772105025462439155921453590389970622641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45891866826797962753603457607815745485113325249206356992226425945011123561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8868016530198370965842791312424063939704182961 : Int) * (94170146703710571238969 : Int) * (45891866826797962753603457607815745485113325249206356992226425945011123561 : Int) = (835102417619710981038092088786532397151541532536488604180949629007209 : Int) * 12818104752772105025462439155921453590389970622641 * 3580238086045689926424121 := rfl
  have hBridge15 : (q11EdgeS003G037082F04LogP2 * (q11EdgeS003G037082F04LogY ^ 2)) = N3.frac (835102417619710981038092088786532397151541532536488604180949629007209) (45891866826797962753603457607815745485113325249206356992226425945011123561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45891866826797962753603457607815745485113325249206356992226425945011123561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45891866826797962753603457607815745485113325249206356992226425945011123561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (835102417619710981038092088786532397151541532536488604180949629007209 : Int) * 45891866826797962753603457607815745485113325249206356992226425945011123561 = (835102417619710981038092088786532397151541532536488604180949629007209 : Int) * 45891866826797962753603457607815745485113325249206356992226425945011123561 := rfl
  have hBridge19 : (q11EdgeS003G037082F04LogP2 * (q11EdgeS003G037082F04LogY ^ 2)) = q11EdgeS003G037082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 2 q11EdgeS003G037082F04LogP2 q11EdgeS003G037082F04LogP3 q11EdgeS003G037082F04LogP2_exact hBridge19
theorem q11EdgeS003G037082F04LogP4_exact : (q11EdgeS003G037082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F04LogP4 := by
  have hBridge1 : q11EdgeS003G037082F04LogP4 = N3.frac (78641717179871554908371228519923388651735888918763807989430439454135902585932560400562727521) (164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881) := rfl
  have hBridge2 : q11EdgeS003G037082F04LogP3 = N3.frac (835102417619710981038092088786532397151541532536488604180949629007209) (45891866826797962753603457607815745485113325249206356992226425945011123561) := rfl
  have hBridge3 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt4 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge8 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge10 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge9.trans hBridge8
  have hInt11 : (45891866826797962753603457607815745485113325249206356992226425945011123561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (835102417619710981038092088786532397151541532536488604180949629007209 : Int) * (94170146703710571238969 : Int) * (164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881 : Int) = (78641717179871554908371228519923388651735888918763807989430439454135902585932560400562727521 : Int) * 45891866826797962753603457607815745485113325249206356992226425945011123561 * 3580238086045689926424121 := rfl
  have hBridge15 : (q11EdgeS003G037082F04LogP3 * (q11EdgeS003G037082F04LogY ^ 2)) = N3.frac (78641717179871554908371228519923388651735888918763807989430439454135902585932560400562727521) (164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78641717179871554908371228519923388651735888918763807989430439454135902585932560400562727521 : Int) * 164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881 = (78641717179871554908371228519923388651735888918763807989430439454135902585932560400562727521 : Int) * 164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881 := rfl
  have hBridge19 : (q11EdgeS003G037082F04LogP3 * (q11EdgeS003G037082F04LogY ^ 2)) = q11EdgeS003G037082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 3 q11EdgeS003G037082F04LogP3 q11EdgeS003G037082F04LogP4 q11EdgeS003G037082F04LogP3_exact hBridge19
theorem q11EdgeS003G037082F04LogP5_exact : (q11EdgeS003G037082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F04LogP5 := by
  have hBridge1 : q11EdgeS003G037082F04LogP5 = N3.frac (7405702043860220306829189335905044924774048625465324732813156513644663194836153765337191684840491797482398923965849) (588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601) := rfl
  have hBridge2 : q11EdgeS003G037082F04LogP4 = N3.frac (78641717179871554908371228519923388651735888918763807989430439454135902585932560400562727521) (164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881) := rfl
  have hBridge3 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt4 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge8 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge10 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge9.trans hBridge8
  have hInt11 : (164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78641717179871554908371228519923388651735888918763807989430439454135902585932560400562727521 : Int) * (94170146703710571238969 : Int) * (588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601 : Int) = (7405702043860220306829189335905044924774048625465324732813156513644663194836153765337191684840491797482398923965849 : Int) * 164303809453038827696442490854399660228751563560248124300023374731710423577316246548903009221814881 * 3580238086045689926424121 := rfl
  have hBridge15 : (q11EdgeS003G037082F04LogP4 * (q11EdgeS003G037082F04LogY ^ 2)) = N3.frac (7405702043860220306829189335905044924774048625465324732813156513644663194836153765337191684840491797482398923965849) (588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7405702043860220306829189335905044924774048625465324732813156513644663194836153765337191684840491797482398923965849 : Int) * 588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601 = (7405702043860220306829189335905044924774048625465324732813156513644663194836153765337191684840491797482398923965849 : Int) * 588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601 := rfl
  have hBridge19 : (q11EdgeS003G037082F04LogP4 * (q11EdgeS003G037082F04LogY ^ 2)) = q11EdgeS003G037082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 4 q11EdgeS003G037082F04LogP4 q11EdgeS003G037082F04LogP5 q11EdgeS003G037082F04LogP4_exact hBridge19
theorem q11EdgeS003G037082F04LogP6_exact : (q11EdgeS003G037082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F04LogP6 := by
  have hBridge1 : q11EdgeS003G037082F04LogP6 = N3.frac (697396047914286165596745444847618136242045688276459432862724374017960917783429473010238616847451096505137825561909692930318572750973969681) (2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721) := rfl
  have hBridge2 : q11EdgeS003G037082F04LogP5 = N3.frac (7405702043860220306829189335905044924774048625465324732813156513644663194836153765337191684840491797482398923965849) (588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601) := rfl
  have hBridge3 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hInt4 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge8 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge10 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge9.trans hBridge8
  have hInt11 : (588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7405702043860220306829189335905044924774048625465324732813156513644663194836153765337191684840491797482398923965849 : Int) * (94170146703710571238969 : Int) * (2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721 : Int) = (697396047914286165596745444847618136242045688276459432862724374017960917783429473010238616847451096505137825561909692930318572750973969681 : Int) * 588246756286163468320707192947237832728271903004385730536336152134362554930712324382212606277402936672847098672754155144601 * 3580238086045689926424121 := rfl
  have hBridge15 : (q11EdgeS003G037082F04LogP5 * (q11EdgeS003G037082F04LogY ^ 2)) = N3.frac (697396047914286165596745444847618136242045688276459432862724374017960917783429473010238616847451096505137825561909692930318572750973969681) (2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (697396047914286165596745444847618136242045688276459432862724374017960917783429473010238616847451096505137825561909692930318572750973969681 : Int) * 2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721 = (697396047914286165596745444847618136242045688276459432862724374017960917783429473010238616847451096505137825561909692930318572750973969681 : Int) * 2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721 := rfl
  have hBridge19 : (q11EdgeS003G037082F04LogP5 * (q11EdgeS003G037082F04LogY ^ 2)) = q11EdgeS003G037082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04LogY ^ 2) 5 q11EdgeS003G037082F04LogP5 q11EdgeS003G037082F04LogP6 q11EdgeS003G037082F04LogP5_exact hBridge19
def q11EdgeS003G037082F04LogPositive : QI := ⟨((1053230694427 : Rat) / 274877906944), ((4212922777953 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F04LogPositive_exact : logPos q11EdgeS003G037082F04LogArgument q11EdgeS003G037082F04LogK = q11EdgeS003G037082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082F04LogArgument q11EdgeS003G037082F04LogK q11EdgeS003G037082F04LogDown q11EdgeS003G037082F04LogUp q11EdgeS003G037082F04LogY q11EdgeS003G037082F04LogH0 q11EdgeS003G037082F04LogP6 q11EdgeS003G037082F04LogPositive
    q11EdgeS003G037082F04LogDown_exact q11EdgeS003G037082F04LogUp_exact q11EdgeS003G037082F04LogY_exact q11EdgeS003G037082F04LogH0_exact q11EdgeS003G037082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F04LogDown = N3.frac (792640080213) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082F04LogUp = N3.frac (396320040107) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G037082F04LogY = N3.frac (-306871547563) (1892151707989) := rfl
  have hBridge7 : q11EdgeS003G037082F04LogH0 = N3.frac (293776171933788610681668337849241153672876135747818491830342826261202605400417226394051055416808066994718229298508958626155284) (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495) := rfl
  have hBridge8 : q11EdgeS003G037082F04LogP6 = N3.frac (697396047914286165596745444847618136242045688276459432862724374017960917783429473010238616847451096505137825561909692930318572750973969681) (2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (792640080213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792640080212 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892151707989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892151707988 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306871547563 : Int) * 1 < (0 : Int) * 1892151707989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306871547562 rfl
  have hBridge16 : q11EdgeS003G037082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082F04LogY) = N3.frac (306871547563) (1892151707989) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306871547563) (1892151707989))
  have hInt18 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306871547563 : Int) * (293776171933788610681668337849241153672876135747818491830342826261202605400417226394051055416808066994718229298508958626155284 : Int) * (550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 : Int) = (-90151548518455677329587275190494559812783001234144326889205975535610480784713655549426577432589365520411765571960532022027810369829772892 : Int) * 1892151707989 * 291182144361650916818750060508882727200494591987170936615486395306509464690702600569195240107314453653059313843013306796577495 := rfl
  have hBridge22 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0) = N3.frac (-90151548518455677329587275190494559812783001234144326889205975535610480784713655549426577432589365520411765571960532022027810369829772892) (550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90151548518455677329587275190494559812783001234144326889205975535610480784713655549426577432589365520411765571960532022027810369829772892 : Int) * (550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 : Int) = (-180303097036911354659174550380989119625566002468288653778411951071220961569427311098853154865178731040823531143921064044055620739659545784 : Int) * 1 * 550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) = N3.frac (-180303097036911354659174550380989119625566002468288653778411951071220961569427311098853154865178731040823531143921064044055620739659545784) (550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3984991536734791779589729664956341845612945062968134734121717099492513305189854117138553819205668557461121401914590554559160827332712308512388400982700238940069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306871547563 : Int) * (697396047914286165596745444847618136242045688276459432862724374017960917783429473010238616847451096505137825561909692930318572750973969681 : Int) * (3984991536734791779589729664956341845612945062968134734121717099492513305189854117138553819205668557461121401914590554559160827332712308512388400982700238940069 : Int) = (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403 : Int) * 1892151707989 * 2106063440848559315117593000858171869494930029961730195711820868247919228018148547234117156331760606470763373158537957815750757374622504023609320721 := rfl
  have hBridge32 : ((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) = N3.frac (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403) (3984991536734791779589729664956341845612945062968134734121717099492513305189854117138553819205668557461121401914590554559160827332712308512388400982700238940069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892151707989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306871547563 : Int) * (-306871547563 : Int) * (3580238086045689926424121 : Int) = (94170146703710571238969 : Int) * 1892151707989 * 1892151707989 := rfl
  have hBridge37 : (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) = N3.frac (94170146703710571238969) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082F04LogY ^ 2) = (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogY) := pow_two q11EdgeS003G037082F04LogY
  have hBridge39 : (q11EdgeS003G037082F04LogY ^ 2) = N3.frac (94170146703710571238969) (3580238086045689926424121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3580238086045689926424121 - (94170146703710571238969 : Int) * 1) * (3580238086045689926424121 : Int) = (3486067939341979355185152 : Int) * 1 * 3580238086045689926424121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2)) = N3.frac (3486067939341979355185152) (3580238086045689926424121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3984991536734791779589729664956341845612945062968134734121717099492513305189854117138553819205668557461121401914590554559160827332712308512388400982700238940069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3580238086045689926424121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3880175256753301373272305349266220918232282023922346463299278048759678480488654918691773978594182401752598296619865717785509411710541975129330219264518943408128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3486067939341979355185152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403 : Int) * 3580238086045689926424121 * (3880175256753301373272305349266220918232282023922346463299278048759678480488654918691773978594182401752598296619865717785509411710541975129330219264518943408128 : Int) = (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403 : Int) * 3984991536734791779589729664956341845612945062968134734121717099492513305189854117138553819205668557461121401914590554559160827332712308512388400982700238940069 * (3486067939341979355185152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))) = N3.frac (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403) (3880175256753301373272305349266220918232282023922346463299278048759678480488654918691773978594182401752598296619865717785509411710541975129330219264518943408128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3880175256753301373272305349266220918232282023922346463299278048759678480488654918691773978594182401752598296619865717785509411710541975129330219264518943408128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1940087628376650686636152674633110459116141011961173231649639024379839240244327459345886989297091200876299148309932858892754705855270987564665109632259471704064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403 : Int) * (1940087628376650686636152674633110459116141011961173231649639024379839240244327459345886989297091200876299148309932858892754705855270987564665109632259471704064 : Int) = (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403 : Int) * 1 * 3880175256753301373272305349266220918232282023922346463299278048759678480488654918691773978594182401752598296619865717785509411710541975129330219264518943408128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2)))) = N3.frac (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403) (1940087628376650686636152674633110459116141011961173231649639024379839240244327459345886989297091200876299148309932858892754705855270987564665109632259471704064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G037082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G037082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G037082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396320040107 : Int) * 1099511627776 - (792640080213 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G037082F04LogUp - q11EdgeS003G037082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792640080213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (792640080213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (792640080213 : Int) = (1 : Int) * 1099511627776 * (792640080213 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082F04LogUp - q11EdgeS003G037082F04LogDown) / q11EdgeS003G037082F04LogDown) = N3.frac (1) (792640080213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1940087628376650686636152674633110459116141011961173231649639024379839240244327459345886989297091200876299148309932858892754705855270987564665109632259471704064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-180303097036911354659174550380989119625566002468288653778411951071220961569427311098853154865178731040823531143921064044055620739659545784 : Int) * 1940087628376650686636152674633110459116141011961173231649639024379839240244327459345886989297091200876299148309932858892754705855270987564665109632259471704064 - (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403 : Int) * 550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555) * (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 : Int) = (-104758141026052234061312471773664798693346053906339575796764129607885350866539979853882727974915080047020984810329345771253854490692487480454876050436210977338023 : Int) * 550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 * 1940087628376650686636152674633110459116141011961173231649639024379839240244327459345886989297091200876299148309932858892754705855270987564665109632259471704064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))))) = N3.frac (-104758141026052234061312471773664798693346053906339575796764129607885350866539979853882727974915080047020984810329345771253854490692487480454876050436210977338023) (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-104758141026052234061312471773664798693346053906339575796764129607885350866539979853882727974915080047020984810329345771253854490692487480454876050436210977338023 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560) * (30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 : Int) = (116973921387288004961635028451744005805091292192531473776947229817944916783730597277644794241545804541024079576191713137543184456919853630624923215527737849440925119076181603337 : Int) * 320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))))) + ((q11EdgeS003G037082F04LogK : Rat) * L2.lo)) = N3.frac (116973921387288004961635028451744005805091292192531473776947229817944916783730597277644794241545804541024079576191713137543184456919853630624923215527737849440925119076181603337) (30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1940087628376650686636152674633110459116141011961173231649639024379839240244327459345886989297091200876299148309932858892754705855270987564665109632259471704064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-180303097036911354659174550380989119625566002468288653778411951071220961569427311098853154865178731040823531143921064044055620739659545784 : Int) * 1940087628376650686636152674633110459116141011961173231649639024379839240244327459345886989297091200876299148309932858892754705855270987564665109632259471704064 + (214011004487777094013114564056559442183062337510348592344973527991212095197852810060117464495881922276492905310791967535176980742692784291537911437403 : Int) * 550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555) * (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 : Int) = (-104758140955428602580346030749336992554681437985929004418349094134044086629439988438591300655076316763379950459086687018692505204084083835366257234228700202995033 : Int) * 550960791789797348370385693331979550778516190674083161293093441827204716784307013275446817148263999131542561123182019869598969343849107555 * 1940087628376650686636152674633110459116141011961173231649639024379839240244327459345886989297091200876299148309932858892754705855270987564665109632259471704064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))))) = N3.frac (-104758140955428602580346030749336992554681437985929004418349094134044086629439988438591300655076316763379950459086687018692505204084083835366257234228700202995033) (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792640080213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-104758140955428602580346030749336992554681437985929004418349094134044086629439988438591300655076316763379950459086687018692505204084083835366257234228700202995033 : Int) * 792640080213 + (1 : Int) * 320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560) * (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 : Int) = (-104758140955024744048998328150046398344929179862573783361777072822464245877940054957343635006770570515795679805741552477541589312407044943339865597627951570029913 : Int) * 320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 * 792640080213 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))))) + ((q11EdgeS003G037082F04LogUp - q11EdgeS003G037082F04LogDown) / q11EdgeS003G037082F04LogDown)) = N3.frac (-104758140955024744048998328150046398344929179862573783361777072822464245877940054957343635006770570515795679805741552477541589312407044943339865597627951570029913) (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-104758140955024744048998328150046398344929179862573783361777072822464245877940054957343635006770570515795679805741552477541589312407044943339865597627951570029913 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560) * (30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 : Int) = (116973921394061714260172743445765544017694543191186084581458494274432826719484712146826916835996411241537703111728661683245146101580066726043742415242873203005867331995029343223 : Int) * 320114458682147363294965191314463225754163266973593583222190439022673474640314030792071353234020048144589359471138921717304526466119712948169743089322812831170560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))))) + ((q11EdgeS003G037082F04LogUp - q11EdgeS003G037082F04LogDown) / q11EdgeS003G037082F04LogDown)) + ((q11EdgeS003G037082F04LogK : Rat) * L2.hi)) = N3.frac (116973921394061714260172743445765544017694543191186084581458494274432826719484712146826916835996411241537703111728661683245146101580066726043742415242873203005867331995029343223) (30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4212922777708 : Int) * 30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 ≤ (116973921387288004961635028451744005805091292192531473776947229817944916783730597277644794241545804541024079576191713137543184456919853630624923215527737849440925119076181603337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25383893951296082819651366692214886178736356461672254129668633131082485909644914995083832440821633328488104730887113363598050848077387412119998675990083178779064035650423488512 rfl
  have hInt115 : (116973921387288004961635028451744005805091292192531473776947229817944916783730597277644794241545804541024079576191713137543184456919853630624923215527737849440925119076181603337 : Int) * 1099511627776 < ((4212922777708 : Int)+1) * 30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5144599804249281874463813448706060491239235862927353645274760482987784117545677846262083661971111131101792374438482655889761810816170417562326981789878677220935964349576511487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))))) + ((q11EdgeS003G037082F04LogK : Rat) * L2.lo))) = N3.frac (4212922777708) 1099511627776 := root129_rdn_cert (4212922777708 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4212922777953 : Int)-1) * 30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 < (116973921394061714260172743445765544017694543191186084581458494274432826719484712146826916835996411241537703111728661683245146101580066726043742415242873203005867331995029343223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24203554514857247059731000850289962704920540935305263724514368823027021179661173329855181071898734010847688708161461085240761045026783712262646280034287368556918708004924162047 rfl
  have hInt119 : (116973921394061714260172743445765544017694543191186084581458494274432826719484712146826916835996411241537703111728661683245146101580066726043742415242873203005867331995029343223 : Int) * 1099511627776 ≤ (4212922777953 : Int) * 30528493755545364694115180140920946669975592324599607774943393614070270027190592841345916102792744459589897105325596019487812658893557829682325657779961856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6324939240688117634384179290630983965055051389294344050429024791043248847529419511490735030894010448742208397164134934247051613866774117419679377745674487443081291995075837952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))))) + ((q11EdgeS003G037082F04LogUp - q11EdgeS003G037082F04LogDown) / q11EdgeS003G037082F04LogDown)) + ((q11EdgeS003G037082F04LogK : Rat) * L2.hi))) = N3.frac (4212922777953) 1099511627776 := root129_rup_cert (4212922777953 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082F04LogPositive.lo = N3.frac (1053230694427) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G037082F04LogPositive.hi = N3.frac (4212922777953) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4212922777708 : Int) * 274877906944 = (1053230694427 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))))) + ((q11EdgeS003G037082F04LogK : Rat) * L2.lo))) = q11EdgeS003G037082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4212922777953 : Int) * 1099511627776 = (4212922777953 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082F04LogY * q11EdgeS003G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F04LogY) * q11EdgeS003G037082F04LogP6) / ((1 : Rat) - (q11EdgeS003G037082F04LogY ^ 2))))) + ((q11EdgeS003G037082F04LogUp - q11EdgeS003G037082F04LogDown) / q11EdgeS003G037082F04LogDown)) + ((q11EdgeS003G037082F04LogK : Rat) * L2.hi))) = q11EdgeS003G037082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082F04LogValue : QI := ⟨((1053230694427 : Rat) / 274877906944), ((4212922777953 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F04LogValue_exact : logI q11EdgeS003G037082F04LogArgument = q11EdgeS003G037082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082F04LogArgument q11EdgeS003G037082F04LogK q11EdgeS003G037082F04LogPositive q11EdgeS003G037082F04LogValue q11EdgeS003G037082F04LogK_exact q11EdgeS003G037082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F04LogArgument = N3.frac (1283497336860638507649130796494193013980419001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (1283497336860638507649130796494193013980419001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283497336860638507649130796494193013980419000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F04LogPositive.lo = N3.frac (1053230694427) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G037082F04LogPositive.hi = N3.frac (4212922777953) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G037082F04LogValue.lo = N3.frac (1053230694427) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G037082F04LogValue.hi = N3.frac (4212922777953) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1053230694427 : Int) * 274877906944 = (1053230694427 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G037082F04LogPositive.lo = q11EdgeS003G037082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4212922777953 : Int) * 1099511627776 = (4212922777953 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G037082F04LogPositive.hi = q11EdgeS003G037082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082F04AtanMagnitude : Rat := ((35725391512513420084501 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082F04AtanReduced : Rat := ((2682114490150000000000 : Rat) / 35725391512513420084501)
def q11EdgeS003G037082F04AtanRatio : Rat := ((2682114490150000000000 : Rat) / 35725391512513420084501)
def q11EdgeS003G037082F04AtanDown : Rat := ((82546780989 : Rat) / 1099511627776)
def q11EdgeS003G037082F04AtanUp : Rat := ((41273390495 : Rat) / 549755813888)
def q11EdgeS003G037082F04AtanIndex : Nat := 0
theorem q11EdgeS003G037082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082F04AtanArgument = q11EdgeS003G037082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082F04AtanArgument = N3.frac (35725391512513420084501) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (35725391512513420084501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35725391512513420084501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082F04AtanMagnitude = N3.frac (35725391512513420084501) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35725391512513420084501 : Int) * 2682114490150000000000 = (35725391512513420084501 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082F04AtanArgument = q11EdgeS003G037082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082F04AtanMagnitude = q11EdgeS003G037082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G037082F04AtanMagnitude = N3.frac (35725391512513420084501) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (35725391512513420084501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33043277022363420084500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (35725391512513420084501 : Int) = (2682114490150000000000 : Int) * 1 * (35725391512513420084501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082F04AtanMagnitude) = N3.frac (2682114490150000000000) (35725391512513420084501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082F04AtanReduced = N3.frac (2682114490150000000000) (35725391512513420084501) := rfl
  have hInt14 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 35725391512513420084501 = (2682114490150000000000 : Int) * 35725391512513420084501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082F04AtanMagnitude) = q11EdgeS003G037082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082F04AtanIndex_exact : atIdx q11EdgeS003G037082F04AtanReduced = q11EdgeS003G037082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G037082F04AtanReduced = N3.frac (2682114490150000000000) (35725391512513420084501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35725391512513420084501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35725391512513420084500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2682114490150000000000 : Int) * 8 < (1 : Int) * 35725391512513420084501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14268475591313420084500 rfl
  have hBridge13 : q11EdgeS003G037082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G037082F04AtanIndex]
theorem q11EdgeS003G037082F04AtanRatio_exact : (q11EdgeS003G037082F04AtanReduced - (q11EdgeS003G037082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082F04AtanReduced * ((q11EdgeS003G037082F04AtanIndex : Rat) / 4)) = q11EdgeS003G037082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G037082F04AtanReduced = N3.frac (2682114490150000000000) (35725391512513420084501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G037082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G037082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G037082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 1 - (0 : Int) * 35725391512513420084501) * (35725391512513420084501 : Int) = (2682114490150000000000 : Int) * 35725391512513420084501 * 1 := rfl
  have hBridge16 : (q11EdgeS003G037082F04AtanReduced - ((q11EdgeS003G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2682114490150000000000) (35725391512513420084501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35725391512513420084501 * 1 := rfl
  have hBridge22 : (q11EdgeS003G037082F04AtanReduced * ((q11EdgeS003G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082F04AtanReduced * ((q11EdgeS003G037082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2682114490150000000000 : Int) * 1 * (35725391512513420084501 : Int) = (2682114490150000000000 : Int) * 35725391512513420084501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082F04AtanReduced - ((q11EdgeS003G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F04AtanReduced * ((q11EdgeS003G037082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2682114490150000000000) (35725391512513420084501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082F04AtanRatio = N3.frac (2682114490150000000000) (35725391512513420084501) := rfl
  have hInt35 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35725391512513420084501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2682114490150000000000 : Int) * 35725391512513420084501 = (2682114490150000000000 : Int) * 35725391512513420084501 := rfl
  have hBridge38 : ((q11EdgeS003G037082F04AtanReduced - ((q11EdgeS003G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F04AtanReduced * ((q11EdgeS003G037082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082F04AtanDown_exact : rdn q11EdgeS003G037082F04AtanRatio = q11EdgeS003G037082F04AtanDown := by
  have hBridge1 : q11EdgeS003G037082F04AtanRatio = N3.frac (2682114490150000000000) (35725391512513420084501) := rfl
  have hInt2 : 0 < (35725391512513420084501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82546780989 : Int) * 35725391512513420084501 ≤ (2682114490150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16698077767742079648511 rfl
  have hInt4 : (2682114490150000000000 : Int) * 1099511627776 < ((82546780989 : Int)+1) * 35725391512513420084501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19027313744771340435989 rfl
  have hBridge5 : (rdn q11EdgeS003G037082F04AtanRatio) = N3.frac (82546780989) 1099511627776 := root129_rdn_cert (82546780989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82546780989 : Int) * 1099511627776 = (82546780989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082F04AtanRatio) = q11EdgeS003G037082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082F04AtanUp_exact : rup q11EdgeS003G037082F04AtanRatio = q11EdgeS003G037082F04AtanUp := by
  have hBridge1 : q11EdgeS003G037082F04AtanRatio = N3.frac (2682114490150000000000) (35725391512513420084501) := rfl
  have hInt2 : 0 < (35725391512513420084501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82546780990 : Int)-1) * 35725391512513420084501 < (2682114490150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16698077767742079648510 rfl
  have hInt4 : (2682114490150000000000 : Int) * 1099511627776 ≤ (82546780990 : Int) * 35725391512513420084501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19027313744771340435990 rfl
  have hBridge5 : (rup q11EdgeS003G037082F04AtanRatio) = N3.frac (82546780990) 1099511627776 := root129_rup_cert (82546780990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F04AtanUp = N3.frac (41273390495) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82546780990 : Int) * 549755813888 = (41273390495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082F04AtanRatio) = q11EdgeS003G037082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082F04AtanH0 : Rat := ((992304660035374613438668312250800894265041671291362378358127723672677645495704043142851649574486951202192646111904064125797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G037082F04AtanH1 : Rat := ((819585090973728096143063807050630066299301544573399102365758874265432056111224239238394139348972809 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G037082F04AtanH2 : Rat := ((135501889418466928834958186579419856188982171482153798546195112333910021077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G037082F04AtanH3 : Rat := ((16006365901332604232542761298607081544281531214135 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G037082F04AtanH4 : Rat := ((13236858276296107535404847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G037082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F04AtanP1 : Rat := ((6813971051645931818121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G037082F04AtanP2 : Rat := ((46430201492668766020609810344003100623970641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G037082F04AtanP3 : Rat := ((316374048893132704862211621138759520058606899683216356695255785561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G037082F04AtanP4 : Rat := ((2155763610649820908240280285958261872961215011044350648277977952082090015313560829950881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G037082F04AtanP5 : Rat := ((14689310837159591275549927598168281952470412609365722936660299275511665836316686804045905964742633275455714601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G037082F04AtanP6 : Rat := ((100092538813034323274580374119113848078133902525117572886316631053427302656238837757199952416092830703017355759188278788043216084721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G037082F04AtanH6_exact : hsum (-q11EdgeS003G037082F04AtanDown ^ 2) 6 0 = q11EdgeS003G037082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge8 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (-6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082F04AtanH5_exact : hsum (-q11EdgeS003G037082F04AtanDown ^ 2) 5 1 = q11EdgeS003G037082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge8 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (-6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6813971051645931818121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH6)) = q11EdgeS003G037082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F04AtanDown ^ 2) 5 0 q11EdgeS003G037082F04AtanH6 q11EdgeS003G037082F04AtanH5 q11EdgeS003G037082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4601d5720d8701dc : q11EdgeS003G037082F04AtanH4 = N3.frac (13236858276296107535404847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanH4_exact : hsum (-q11EdgeS003G037082F04AtanDown ^ 2) 4 2 = q11EdgeS003G037082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge8 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (-6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F04AtanH4 = N3.frac (13236858276296107535404847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4601d5720d8701dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6813971051645931818121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6813971051645931818121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH5) = N3.frac (-6813971051645931818121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6813971051645931818121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236858276296107535404847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH5)) = N3.frac (13236858276296107535404847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236858276296107535404847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236858276296107535404847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH5)) = q11EdgeS003G037082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F04AtanDown ^ 2) 4 1 q11EdgeS003G037082F04AtanH5 q11EdgeS003G037082F04AtanH4 q11EdgeS003G037082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43ada4d39cf3acc2 : q11EdgeS003G037082F04AtanH3 = N3.frac (16006365901332604232542761298607081544281531214135) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanH3_exact : hsum (-q11EdgeS003G037082F04AtanDown ^ 2) 3 3 = q11EdgeS003G037082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge8 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (-6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F04AtanH3 = N3.frac (16006365901332604232542761298607081544281531214135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43ada4d39cf3acc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F04AtanH4 = N3.frac (13236858276296107535404847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4601d5720d8701dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6813971051645931818121 : Int) * (13236858276296107535404847 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10021729901046838242538837324575953133389536943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH4) = N3.frac (-10021729901046838242538837324575953133389536943) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10021729901046838242538837324575953133389536943 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16006365901332604232542761298607081544281531214135 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH4)) = N3.frac (16006365901332604232542761298607081544281531214135) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16006365901332604232542761298607081544281531214135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16006365901332604232542761298607081544281531214135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH4)) = q11EdgeS003G037082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F04AtanDown ^ 2) 3 2 q11EdgeS003G037082F04AtanH4 q11EdgeS003G037082F04AtanH3 q11EdgeS003G037082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7826df89942ee9a0 : q11EdgeS003G037082F04AtanH2 = N3.frac (135501889418466928834958186579419856188982171482153798546195112333910021077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanH2_exact : hsum (-q11EdgeS003G037082F04AtanDown ^ 2) 2 4 = q11EdgeS003G037082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge8 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (-6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F04AtanH2 = N3.frac (135501889418466928834958186579419856188982171482153798546195112333910021077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7826df89942ee9a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F04AtanH3 = N3.frac (16006365901332604232542761298607081544281531214135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43ada4d39cf3acc2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6813971051645931818121 : Int) * (16006365901332604232542761298607081544281531214135 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-109066913893732908591144195556973905946817715453772245833713033124340335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH3) = N3.frac (-109066913893732908591144195556973905946817715453772245833713033124340335) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-109066913893732908591144195556973905946817715453772245833713033124340335 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135501889418466928834958186579419856188982171482153798546195112333910021077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH3)) = N3.frac (135501889418466928834958186579419856188982171482153798546195112333910021077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135501889418466928834958186579419856188982171482153798546195112333910021077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135501889418466928834958186579419856188982171482153798546195112333910021077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH3)) = q11EdgeS003G037082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F04AtanDown ^ 2) 2 3 q11EdgeS003G037082F04AtanH3 q11EdgeS003G037082F04AtanH2 q11EdgeS003G037082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bb2f2be7c704437e : q11EdgeS003G037082F04AtanH1 = N3.frac (819585090973728096143063807050630066299301544573399102365758874265432056111224239238394139348972809) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanH1_exact : hsum (-q11EdgeS003G037082F04AtanDown ^ 2) 1 5 = q11EdgeS003G037082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge8 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (-6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F04AtanH1 = N3.frac (819585090973728096143063807050630066299301544573399102365758874265432056111224239238394139348972809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb2f2be7c704437e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F04AtanH2 = N3.frac (135501889418466928834958186579419856188982171482153798546195112333910021077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7826df89942ee9a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6813971051645931818121 : Int) * (135501889418466928834958186579419856188982171482153798546195112333910021077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-923305951940761859673183274882499274246565511304071354617381582040846104774124173482088040536317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH2) = N3.frac (-923305951940761859673183274882499274246565511304071354617381582040846104774124173482088040536317) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-923305951940761859673183274882499274246565511304071354617381582040846104774124173482088040536317 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819585090973728096143063807050630066299301544573399102365758874265432056111224239238394139348972809 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH2)) = N3.frac (819585090973728096143063807050630066299301544573399102365758874265432056111224239238394139348972809) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819585090973728096143063807050630066299301544573399102365758874265432056111224239238394139348972809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819585090973728096143063807050630066299301544573399102365758874265432056111224239238394139348972809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH2)) = q11EdgeS003G037082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F04AtanDown ^ 2) 1 4 q11EdgeS003G037082F04AtanH2 q11EdgeS003G037082F04AtanH1 q11EdgeS003G037082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7483fe8aa12d38bb : q11EdgeS003G037082F04AtanH0 = N3.frac (992304660035374613438668312250800894265041671291362378358127723672677645495704043142851649574486951202192646111904064125797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanH0_exact : hsum (-q11EdgeS003G037082F04AtanDown ^ 2) 0 6 = q11EdgeS003G037082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge8 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (-6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F04AtanH0 = N3.frac (992304660035374613438668312250800894265041671291362378358127723672677645495704043142851649574486951202192646111904064125797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7483fe8aa12d38bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F04AtanH1 = N3.frac (819585090973728096143063807050630066299301544573399102365758874265432056111224239238394139348972809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb2f2be7c704437e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6813971051645931818121 : Int) * (819585090973728096143063807050630066299301544573399102365758874265432056111224239238394139348972809 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1861543028085193578860568970358677351895058947888674081676128595471688980779816789561811438366113900630075097603720823963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH1) = N3.frac (-1861543028085193578860568970358677351895058947888674081676128595471688980779816789561811438366113900630075097603720823963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1861543028085193578860568970358677351895058947888674081676128595471688980779816789561811438366113900630075097603720823963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992304660035374613438668312250800894265041671291362378358127723672677645495704043142851649574486951202192646111904064125797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH1)) = N3.frac (992304660035374613438668312250800894265041671291362378358127723672677645495704043142851649574486951202192646111904064125797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992304660035374613438668312250800894265041671291362378358127723672677645495704043142851649574486951202192646111904064125797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992304660035374613438668312250800894265041671291362378358127723672677645495704043142851649574486951202192646111904064125797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F04AtanDown ^ 2)) * q11EdgeS003G037082F04AtanH1)) = q11EdgeS003G037082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F04AtanDown ^ 2) 0 5 q11EdgeS003G037082F04AtanH1 q11EdgeS003G037082F04AtanH0 q11EdgeS003G037082F04AtanH1_exact hBridge33
theorem q11EdgeS003G037082F04AtanP0_exact : (q11EdgeS003G037082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4829ad0add870326 : q11EdgeS003G037082F04AtanP1 = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanP1_exact : (q11EdgeS003G037082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G037082F04AtanP1 = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4829ad0add870326
  have hBridge2 : q11EdgeS003G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge10 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6813971051645931818121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F04AtanP0 * (q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6813971051645931818121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6813971051645931818121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F04AtanP0 * (q11EdgeS003G037082F04AtanDown ^ 2)) = q11EdgeS003G037082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04AtanDown ^ 2) 0 q11EdgeS003G037082F04AtanP0 q11EdgeS003G037082F04AtanP1 q11EdgeS003G037082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2eec65aa8c6d4fe2 : q11EdgeS003G037082F04AtanP2 = N3.frac (46430201492668766020609810344003100623970641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanP2_exact : (q11EdgeS003G037082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G037082F04AtanP2 = N3.frac (46430201492668766020609810344003100623970641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2eec65aa8c6d4fe2
  have hBridge2 : q11EdgeS003G037082F04AtanP1 = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4829ad0add870326
  have hBridge3 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge10 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6813971051645931818121 : Int) * (6813971051645931818121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (46430201492668766020609810344003100623970641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F04AtanP1 * (q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (46430201492668766020609810344003100623970641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46430201492668766020609810344003100623970641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (46430201492668766020609810344003100623970641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F04AtanP1 * (q11EdgeS003G037082F04AtanDown ^ 2)) = q11EdgeS003G037082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04AtanDown ^ 2) 1 q11EdgeS003G037082F04AtanP1 q11EdgeS003G037082F04AtanP2 q11EdgeS003G037082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_89c219e52047dedc : q11EdgeS003G037082F04AtanP3 = N3.frac (316374048893132704862211621138759520058606899683216356695255785561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanP3_exact : (q11EdgeS003G037082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G037082F04AtanP3 = N3.frac (316374048893132704862211621138759520058606899683216356695255785561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89c219e52047dedc
  have hBridge2 : q11EdgeS003G037082F04AtanP2 = N3.frac (46430201492668766020609810344003100623970641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2eec65aa8c6d4fe2
  have hBridge3 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge10 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46430201492668766020609810344003100623970641 : Int) * (6813971051645931818121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (316374048893132704862211621138759520058606899683216356695255785561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F04AtanP2 * (q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (316374048893132704862211621138759520058606899683216356695255785561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316374048893132704862211621138759520058606899683216356695255785561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (316374048893132704862211621138759520058606899683216356695255785561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F04AtanP2 * (q11EdgeS003G037082F04AtanDown ^ 2)) = q11EdgeS003G037082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04AtanDown ^ 2) 2 q11EdgeS003G037082F04AtanP2 q11EdgeS003G037082F04AtanP3 q11EdgeS003G037082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_087c9711a9f3349c : q11EdgeS003G037082F04AtanP4 = N3.frac (2155763610649820908240280285958261872961215011044350648277977952082090015313560829950881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanP4_exact : (q11EdgeS003G037082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G037082F04AtanP4 = N3.frac (2155763610649820908240280285958261872961215011044350648277977952082090015313560829950881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_087c9711a9f3349c
  have hBridge2 : q11EdgeS003G037082F04AtanP3 = N3.frac (316374048893132704862211621138759520058606899683216356695255785561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89c219e52047dedc
  have hBridge3 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge10 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (316374048893132704862211621138759520058606899683216356695255785561 : Int) * (6813971051645931818121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2155763610649820908240280285958261872961215011044350648277977952082090015313560829950881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F04AtanP3 * (q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (2155763610649820908240280285958261872961215011044350648277977952082090015313560829950881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2155763610649820908240280285958261872961215011044350648277977952082090015313560829950881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2155763610649820908240280285958261872961215011044350648277977952082090015313560829950881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F04AtanP3 * (q11EdgeS003G037082F04AtanDown ^ 2)) = q11EdgeS003G037082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04AtanDown ^ 2) 3 q11EdgeS003G037082F04AtanP3 q11EdgeS003G037082F04AtanP4 q11EdgeS003G037082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_05f042055636f33f : q11EdgeS003G037082F04AtanP5 = N3.frac (14689310837159591275549927598168281952470412609365722936660299275511665836316686804045905964742633275455714601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanP5_exact : (q11EdgeS003G037082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G037082F04AtanP5 = N3.frac (14689310837159591275549927598168281952470412609365722936660299275511665836316686804045905964742633275455714601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05f042055636f33f
  have hBridge2 : q11EdgeS003G037082F04AtanP4 = N3.frac (2155763610649820908240280285958261872961215011044350648277977952082090015313560829950881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_087c9711a9f3349c
  have hBridge3 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge10 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2155763610649820908240280285958261872961215011044350648277977952082090015313560829950881 : Int) * (6813971051645931818121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14689310837159591275549927598168281952470412609365722936660299275511665836316686804045905964742633275455714601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F04AtanP4 * (q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (14689310837159591275549927598168281952470412609365722936660299275511665836316686804045905964742633275455714601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14689310837159591275549927598168281952470412609365722936660299275511665836316686804045905964742633275455714601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14689310837159591275549927598168281952470412609365722936660299275511665836316686804045905964742633275455714601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F04AtanP4 * (q11EdgeS003G037082F04AtanDown ^ 2)) = q11EdgeS003G037082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04AtanDown ^ 2) 4 q11EdgeS003G037082F04AtanP4 q11EdgeS003G037082F04AtanP5 q11EdgeS003G037082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_146c7eca1a55c524 : q11EdgeS003G037082F04AtanP6 = N3.frac (100092538813034323274580374119113848078133902525117572886316631053427302656238837757199952416092830703017355759188278788043216084721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanP6_exact : (q11EdgeS003G037082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G037082F04AtanP6 = N3.frac (100092538813034323274580374119113848078133902525117572886316631053427302656238837757199952416092830703017355759188278788043216084721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_146c7eca1a55c524
  have hBridge2 : q11EdgeS003G037082F04AtanP5 = N3.frac (14689310837159591275549927598168281952470412609365722936660299275511665836316686804045905964742633275455714601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05f042055636f33f
  have hBridge3 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82546780989 : Int) * (82546780989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6813971051645931818121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F04AtanDown ^ 2) = (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanDown) := pow_two q11EdgeS003G037082F04AtanDown
  have hBridge10 : (q11EdgeS003G037082F04AtanDown ^ 2) = N3.frac (6813971051645931818121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14689310837159591275549927598168281952470412609365722936660299275511665836316686804045905964742633275455714601 : Int) * (6813971051645931818121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (100092538813034323274580374119113848078133902525117572886316631053427302656238837757199952416092830703017355759188278788043216084721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F04AtanP5 * (q11EdgeS003G037082F04AtanDown ^ 2)) = N3.frac (100092538813034323274580374119113848078133902525117572886316631053427302656238837757199952416092830703017355759188278788043216084721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100092538813034323274580374119113848078133902525117572886316631053427302656238837757199952416092830703017355759188278788043216084721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (100092538813034323274580374119113848078133902525117572886316631053427302656238837757199952416092830703017355759188278788043216084721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F04AtanP5 * (q11EdgeS003G037082F04AtanDown ^ 2)) = q11EdgeS003G037082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F04AtanDown ^ 2) 5 q11EdgeS003G037082F04AtanP5 q11EdgeS003G037082F04AtanP6 q11EdgeS003G037082F04AtanP5_exact hBridge19
def q11EdgeS003G037082F04AtanSeries : QI := ⟨((1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Rat) / (5005 * 2 ^ 520)), ((1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G037082F04AtanShifted : QI := ⟨((1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Rat) / (5005 * 2 ^ 520)), ((1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G037082F04AtanPositive : QI := ⟨((490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423 : Rat) / (95462799072265625 * 2 ^ 520)), ((490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G037082F04AtanValue : QI := ⟨((102794788205 : Rat) / 68719476736), ((822358305641 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e1848b01d947a97e : q11EdgeS003G037082F04AtanSeries.lo = N3.frac (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1366e8e26aba3ea6 : q11EdgeS003G037082F04AtanSeries.hi = N3.frac (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanSeries_exact : atser q11EdgeS003G037082F04AtanRatio = q11EdgeS003G037082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082F04AtanRatio q11EdgeS003G037082F04AtanDown q11EdgeS003G037082F04AtanUp q11EdgeS003G037082F04AtanH0 q11EdgeS003G037082F04AtanP6 q11EdgeS003G037082F04AtanSeries
    q11EdgeS003G037082F04AtanDown_exact q11EdgeS003G037082F04AtanUp_exact q11EdgeS003G037082F04AtanH0_exact q11EdgeS003G037082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F04AtanDown = N3.frac (82546780989) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082F04AtanUp = N3.frac (41273390495) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G037082F04AtanH0 = N3.frac (992304660035374613438668312250800894265041671291362378358127723672677645495704043142851649574486951202192646111904064125797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7483fe8aa12d38bb
  have hBridge7 : q11EdgeS003G037082F04AtanP6 = N3.frac (100092538813034323274580374119113848078133902525117572886316631053427302656238837757199952416092830703017355759188278788043216084721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_146c7eca1a55c524
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82546780989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82546780989 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (82546780989 : Int) * (992304660035374613438668312250800894265041671291362378358127723672677645495704043142851649574486951202192646111904064125797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (81911555446304169208092289355181127058741740959046619053762522614097632325930063989674782358342549402925726615185727167171176704073233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanH0) = N3.frac (81911555446304169208092289355181127058741740959046619053762522614097632325930063989674782358342549402925726615185727167171176704073233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82546780989 : Int) * (100092538813034323274580374119113848078133902525117572886316631053427302656238837757199952416092830703017355759188278788043216084721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8262316880032526301886611453288174616062737811556754360522023538475579910197565294819488429972436295135028567319612673532477710012666456169069 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanP6) = N3.frac (8262316880032526301886611453288174616062737811556754360522023538475579910197565294819488429972436295135028567319612673532477710012666456169069) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8262316880032526301886611453288174616062737811556754360522023538475579910197565294819488429972436295135028567319612673532477710012666456169069 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8262316880032526301886611453288174616062737811556754360522023538475579910197565294819488429972436295135028567319612673532477710012666456169069 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanP6) / (13 : Rat)) = N3.frac (8262316880032526301886611453288174616062737811556754360522023538475579910197565294819488429972436295135028567319612673532477710012666456169069) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((81911555446304169208092289355181127058741740959046619053762522614097632325930063989674782358342549402925726615185727167171176704073233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8262316880032526301886611453288174616062737811556754360522023538475579910197565294819488429972436295135028567319612673532477710012666456169069 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanH0) - ((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanP6) / (13 : Rat))) = N3.frac (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((81911555446304169208092289355181127058741740959046619053762522614097632325930063989674782358342549402925726615185727167171176704073233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8262316880032526301886611453288174616062737811556754360522023538475579910197565294819488429972436295135028567319612673532477710012666456169069 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1287324925949824511068291389770170245261121720364886169326411050706262354955475093046861692566097023163920444283980595770901623709221502119534110564762723122669 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanH0) + ((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanP6) / (13 : Rat))) = N3.frac (1287324925949824511068291389770170245261121720364886169326411050706262354955475093046861692566097023163920444283980595770901623709221502119534110564762723122669) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41273390495 : Int) * 1099511627776 - (82546780989 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G037082F04AtanUp - q11EdgeS003G037082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1287324925949824511068291389770170245261121720364886169326411050706262354955475093046861692566097023163920444283980595770901623709221502119534110564762723122669 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanH0) + ((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F04AtanUp - q11EdgeS003G037082F04AtanDown)) = N3.frac (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082F04AtanSeries.lo = N3.frac (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1848b01d947a97e
  have hBridge52 : q11EdgeS003G037082F04AtanSeries.hi = N3.frac (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1366e8e26aba3ea6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanH0) - ((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanP6) / (13 : Rat))) = q11EdgeS003G037082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanH0) + ((q11EdgeS003G037082F04AtanDown * q11EdgeS003G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F04AtanUp - q11EdgeS003G037082F04AtanDown)) = q11EdgeS003G037082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0ec270cf1e073c83 : q11EdgeS003G037082F04AtanShifted.lo = N3.frac (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fd078f2ff78af38 : q11EdgeS003G037082F04AtanShifted.hi = N3.frac (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanShifted_exact : atanS q11EdgeS003G037082F04AtanReduced = q11EdgeS003G037082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082F04AtanReduced q11EdgeS003G037082F04AtanRatio q11EdgeS003G037082F04AtanIndex q11EdgeS003G037082F04AtanSeries q11EdgeS003G037082F04AtanShifted
    q11EdgeS003G037082F04AtanIndex_exact q11EdgeS003G037082F04AtanRatio_exact q11EdgeS003G037082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F04AtanSeries.lo = N3.frac (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1848b01d947a97e
  have hBridge5 : q11EdgeS003G037082F04AtanSeries.hi = N3.frac (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1366e8e26aba3ea6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G037082F04AtanSeries.lo) = N3.frac (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G037082F04AtanSeries.hi) = N3.frac (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G037082F04AtanShifted.lo = N3.frac (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec270cf1e073c83
  have hBridge17 : q11EdgeS003G037082F04AtanShifted.hi = N3.frac (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fd078f2ff78af38
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G037082F04AtanSeries.lo) = q11EdgeS003G037082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G037082F04AtanSeries.hi) = q11EdgeS003G037082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G037082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b001e49825ee458b : q11EdgeS003G037082F04AtanPositive.lo = N3.frac (490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcedd2d32f39a3e4 : q11EdgeS003G037082F04AtanPositive.hi = N3.frac (490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F04AtanPositive_exact : atanP q11EdgeS003G037082F04AtanMagnitude = q11EdgeS003G037082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082F04AtanMagnitude q11EdgeS003G037082F04AtanReduced q11EdgeS003G037082F04AtanShifted q11EdgeS003G037082F04AtanPositive
    q11EdgeS003G037082F04AtanReduced_exact q11EdgeS003G037082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F04AtanMagnitude = N3.frac (35725391512513420084501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (35725391512513420084501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33043277022363420084500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082F04AtanShifted.lo = N3.frac (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec270cf1e073c83
  have hBridge24 : q11EdgeS003G037082F04AtanShifted.hi = N3.frac (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fd078f2ff78af38
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1287324925965448862562622930888235139396236517725157903030449231316312435538400078599654619494799155209753221599635529561164263856813219237808948432720705453549 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F04AtanShifted.hi) = N3.frac (490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1287324925949818149084293764724917792570302688470431801018296152005404752997350466850330840440820012157829365508033341798904787607462882111697400811591472939539 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F04AtanShifted.lo) = N3.frac (490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082F04AtanPositive.lo = N3.frac (490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b001e49825ee458b
  have hBridge46 : q11EdgeS003G037082F04AtanPositive.hi = N3.frac (490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcedd2d32f39a3e4
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F04AtanShifted.hi) = q11EdgeS003G037082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F04AtanShifted.lo) = q11EdgeS003G037082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082F04AtanValue_exact : atanI q11EdgeS003G037082F04AtanArgument = q11EdgeS003G037082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082F04AtanArgument q11EdgeS003G037082F04AtanMagnitude q11EdgeS003G037082F04AtanPositive q11EdgeS003G037082F04AtanValue
    q11EdgeS003G037082F04AtanMagnitude_exact q11EdgeS003G037082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F04AtanArgument = N3.frac (35725391512513420084501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (35725391512513420084501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35725391512513420084501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F04AtanPositive.lo = N3.frac (490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b001e49825ee458b
  have hBridge10 : q11EdgeS003G037082F04AtanPositive.hi = N3.frac (490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcedd2d32f39a3e4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1644716611280 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 213705839448595678107703543970408331191004113618989076371656959765893486650129544908819144536213916254543345310468378633750038725133518628300340143959996408901416527748661248 rfl
  have hInt13 : (490143402923865637303182282217516929349191963966133153907698206006969558145349664674250972168605334807156790416672024826881677253697122878171522166290272792434792904176812423 : Int) * 1099511627776 < ((1644716611280 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113960560401808123080616744682034343945881755189921709055620506180529506369978378034996191705609089876260411770700384474272608655109609216337845467736541191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G037082F04AtanPositive.lo) = N3.frac (1644716611280) 1099511627776 := root129_rdn_cert (1644716611280 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1644716611282 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 213839261724606635031812092302313093423658923971413562942753596276285778696980008171972229666416987341894600132107799496164739799213823679746194379953463487319828135344603135 rfl
  have hInt17 : (490143402924163769504648364731053413130713663165871313748153011161845328551616789532771153598205903853255640354022844183445491347203673502299883610686781715387727789754826361 : Int) * 1099511627776 ≤ (1644716611282 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 113827138125797166156508196350129581713226944837497222484523869670137214323127914771843106575406018788909156949060963611857907581029304164891991231743074112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G037082F04AtanPositive.hi) = N3.frac (1644716611282) 1099511627776 := root129_rup_cert (1644716611282 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082F04AtanValue.lo = N3.frac (102794788205) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G037082F04AtanValue.hi = N3.frac (822358305641) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644716611280 : Int) * 68719476736 = (102794788205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082F04AtanPositive.lo) = q11EdgeS003G037082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644716611282 : Int) * 549755813888 = (822358305641 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082F04AtanPositive.hi) = q11EdgeS003G037082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082F04 : EV := ⟨⟨((7656858316831 : Rat) / 1099511627776), ((7656858317663 : Rat) / 1099511627776)⟩, ⟨((1053230694427 : Rat) / 549755813888), ((4212922777953 : Rat) / 2199023255552)⟩, ⟨((102794788205 : Rat) / 68719476736), ((822358305641 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G037082F04AtU_exact : edge q11EdgeS003G037082F04U q11EdgeS003G037082Y = q11EdgeS003G037082F04 := by
  refine q11Edge082_exact q11EdgeS003G037082F04U q11EdgeS003G037082Y q11EdgeS003G037082F04LogArgument q11EdgeS003G037082F04AtanArgument q11EdgeS003G037082F04LogValue q11EdgeS003G037082F04AtanValue q11EdgeS003G037082F04
    q11EdgeS003G037082F04LogArgument_exact q11EdgeS003G037082F04AtanArgument_exact q11EdgeS003G037082F04LogValue_exact q11EdgeS003G037082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F04U = N3.frac (35725391512513420084501) (5274355490485406245000) := rfl
  have hBridge5 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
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
  have hInt17 : 0 < (5274355490485406245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5274355490485406244999 rfl
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (35725391512513420084501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35725391512513420084501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082F04LogValue.lo = N3.frac (1053230694427) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G037082F04LogValue.hi = N3.frac (4212922777953) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1053230694427 : Int) * (549755813888 : Int) = (1053230694427 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.lo) = N3.frac (1053230694427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4212922777953 : Int) * (2199023255552 : Int) = (4212922777953 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.hi) = N3.frac (4212922777953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082F04AtanValue.lo = N3.frac (102794788205) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G037082F04AtanValue.hi = N3.frac (822358305641) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1053230694427 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (503474880539 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.lo) - (1 : Rat)) = N3.frac (503474880539) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35725391512513420084501 : Int) * (503474880539 : Int) * (2899607595406445950406292930560000 : Int) = (17986837223971698700678464260426039 : Int) * 5274355490485406245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.lo) - (1 : Rat))) = N3.frac (17986837223971698700678464260426039) (2899607595406445950406292930560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (566329608477821474688729088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (102794788205 : Int) * (566329608477821474688729088 : Int) = (430792798369579388563671875 : Int) * 1054871098097081249 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082F04AtanValue.lo) = N3.frac (430792798369579388563671875) (566329608477821474688729088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (566329608477821474688729088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17986837223971698700678464260426039 : Int) * 566329608477821474688729088 + (430792798369579388563671875 : Int) * 2899607595406445950406292930560000) * (2899607595406445950406292930560000 : Int) = (20192496351623945170124464260426039 : Int) * 2899607595406445950406292930560000 * 566329608477821474688729088 := rfl
  have hBridge57 : ((q11EdgeS003G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F04AtanValue.lo)) = N3.frac (20192496351623945170124464260426039) (2899607595406445950406292930560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4212922777953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2013899522401 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.hi) - (1 : Rat)) = N3.frac (2013899522401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35725391512513420084501 : Int) * (2013899522401 : Int) * (11598430381625783801625171722240000 : Int) = (71947348904639515723279644962406901 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.hi) - (1 : Rat))) = N3.frac (71947348904639515723279644962406901) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (822358305641 : Int) * (4530636867822571797509832704 : Int) = (3446342386960825912400234375 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082F04AtanValue.hi) = N3.frac (3446342386960825912400234375) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((71947348904639515723279644962406901 : Int) * 4530636867822571797509832704 + (3446342386960825912400234375 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (80769985415259230059024244962406901 : Int) * 11598430381625783801625171722240000 * 4530636867822571797509832704 := rfl
  have hBridge77 : ((q11EdgeS003G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F04AtanValue.hi)) = N3.frac (80769985415259230059024244962406901) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2899607595406445950406292930560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7656858316831 : Int) * 2899607595406445950406292930560000 ≤ (20192496351623945170124464260426039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 802227866818754622994157890699264 rfl
  have hInt80 : (20192496351623945170124464260426039 : Int) * 1099511627776 < ((7656858316831 : Int)+1) * 2899607595406445950406292930560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097379728587691327412135039860735 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F04AtanValue.lo))) = N3.frac (7656858316831) 1099511627776 := root129_rdn_cert (7656858316831 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7656858317663 : Int)-1) * 11598430381625783801625171722240000 < (80769985415259230059024244962406901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427755452373042202958095162802175 rfl
  have hInt84 : (80769985415259230059024244962406901 : Int) * 1099511627776 ≤ (7656858317663 : Int) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11170674929252741598667076559437824 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F04AtanValue.hi))) = N3.frac (7656858317663) 1099511627776 := root129_rup_cert (7656858317663 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082F04.g.lo = N3.frac (7656858316831) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7656858316831 : Int) * 1099511627776 = (7656858316831 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F04AtanValue.lo))) = q11EdgeS003G037082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082F04.g.hi = N3.frac (7656858317663) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7656858317663 : Int) * 1099511627776 = (7656858317663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F04AtanValue.hi))) = q11EdgeS003G037082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082F04.l.lo = N3.frac (1053230694427) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1053230694427 : Int) * 549755813888 = (1053230694427 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.lo) = q11EdgeS003G037082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082F04.l.hi = N3.frac (4212922777953) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4212922777953 : Int) * 2199023255552 = (4212922777953 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F04LogValue.hi) = q11EdgeS003G037082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082F04.a.lo = N3.frac (102794788205) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (102794788205 : Int) * 68719476736 = (102794788205 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G037082F04AtanValue.lo = q11EdgeS003G037082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082F04.a.hi = N3.frac (822358305641) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (822358305641 : Int) * 549755813888 = (822358305641 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G037082F04AtanValue.hi = q11EdgeS003G037082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082F04_exact : edge (q11EdgeS003G037082X + frequencyEdge 4) q11EdgeS003G037082Y = q11EdgeS003G037082F04 := by
  rw [q11EdgeS003G037082F04U_exact]
  exact q11EdgeS003G037082F04AtU_exact

end Li2Lean.P0.Q11Data
end
