/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G013.Coordinates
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
def q11EdgeS004G013082F04U : Rat := ((37054993952555203039549 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082F04LogArgument : Rat := ((1388281129615519226231151174030420448458123401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082F04AtanArgument : Rat := ((37054993952555203039549 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082F04U_exact : q11EdgeS004G013082X + frequencyEdge 4 = q11EdgeS004G013082F04U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 2 + (9 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (37054993952555203039549 : Int) * 5580025277611661005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G013082X + frequencyEdge 4) = N3.frac (37054993952555203039549) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082F04U = N3.frac (37054993952555203039549) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37054993952555203039549 : Int) * 5580025277611661005000 = (37054993952555203039549 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X + frequencyEdge 4) = q11EdgeS004G013082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082F04LogArgument_exact : q11EdgeS004G013082F04U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082F04LogArgument := by
  have hBridge1 : q11EdgeS004G013082F04U = N3.frac (37054993952555203039549) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37054993952555203039549 : Int) * (37054993952555203039549 : Int) * (31136682098785094467084575955037610025000000 : Int) = (1373072576823902668849548674030420448458123401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082F04U * q11EdgeS004G013082F04U) = N3.frac (1373072576823902668849548674030420448458123401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04U ^ 2) = (q11EdgeS004G013082F04U * q11EdgeS004G013082F04U) := pow_two q11EdgeS004G013082F04U
  have hBridge8 : (q11EdgeS004G013082F04U ^ 2) = N3.frac (1373072576823902668849548674030420448458123401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1373072576823902668849548674030420448458123401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (1388281129615519226231151174030420448458123401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082F04U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (1388281129615519226231151174030420448458123401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082F04LogArgument = N3.frac (1388281129615519226231151174030420448458123401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1388281129615519226231151174030420448458123401 : Int) * 31136682098785094467084575955037610025000000 = (1388281129615519226231151174030420448458123401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082F04U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082F04AtanArgument_exact : q11EdgeS004G013082F04U / q11EdgeS004G013082Y = q11EdgeS004G013082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G013082F04U = N3.frac (37054993952555203039549) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37054993952555203039549 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (37054993952555203039549 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082F04U / q11EdgeS004G013082Y) = N3.frac (37054993952555203039549) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082F04AtanArgument = N3.frac (37054993952555203039549) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37054993952555203039549 : Int) * 3899814456050000000000 = (37054993952555203039549 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082F04U / q11EdgeS004G013082Y) = q11EdgeS004G013082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082F04LogK : Int := 6
def q11EdgeS004G013082F04LogDown : Rat := ((765993246221 : Rat) / 1099511627776)
def q11EdgeS004G013082F04LogUp : Rat := ((382996623111 : Rat) / 549755813888)
def q11EdgeS004G013082F04LogY : Rat := ((-333518381555 : Rat) / 1865504873997)
theorem q11EdgeS004G013082F04LogK_exact : logRed q11EdgeS004G013082F04LogArgument = q11EdgeS004G013082F04LogK := by
  have hBridge1 : q11EdgeS004G013082F04LogArgument = N3.frac (1388281129615519226231151174030420448458123401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5423640642002698003276172229016760834563399 : Int) * 1388281129615519226231151174030420448458123401 + (241822103370543019666239039520830368548234188 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082F04LogArgument.num = (1388281129615519226231151174030420448458123401 : Int) ∧ q11EdgeS004G013082F04LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (-5423640642002698003276172229016760834563399) (241822103370543019666239039520830368548234188) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1388281129615519226231151174030420448458123401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1388281129615519226231151174030420448458123401 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1388281129615519226231151174030420448458123401 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (996373827161123022946706430561203520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1388281129615519226231151174030420448458123401 : Int) * 1 * (996373827161123022946706430561203520800000000 : Int) = (1388281129615519226231151174030420448458123401 : Int) * 31136682098785094467084575955037610025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082F04LogArgument / pow2z (5 : Int)) = N3.frac (1388281129615519226231151174030420448458123401) (996373827161123022946706430561203520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (996373827161123022946706430561203520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996373827161123022946706430561203520799999999 rfl
  have hInt41 : (4 : Int) * 996373827161123022946706430561203520800000000 < (1388281129615519226231151174030420448458123401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179348080202065586906627799846447262174370202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G013082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G013082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1388281129615519226231151174030420448458123401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G013082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G013082F04LogDown_exact : rdn (q11EdgeS004G013082F04LogArgument / pow2z q11EdgeS004G013082F04LogK) = q11EdgeS004G013082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F04LogArgument = N3.frac (1388281129615519226231151174030420448458123401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1992747654322246045893412861122407041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1388281129615519226231151174030420448458123401 : Int) * 1 * (1992747654322246045893412861122407041600000000 : Int) = (1388281129615519226231151174030420448458123401 : Int) * 31136682098785094467084575955037610025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F04LogArgument / pow2z q11EdgeS004G013082F04LogK) = N3.frac (1388281129615519226231151174030420448458123401) (1992747654322246045893412861122407041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1992747654322246045893412861122407041600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (765993246221 : Int) * 1992747654322246045893412861122407041600000000 ≤ (1388281129615519226231151174030420448458123401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683175155060361344777030389374180210187186176 rfl
  have hInt18 : (1388281129615519226231151174030420448458123401 : Int) * 1099511627776 < ((765993246221 : Int)+1) * 1992747654322246045893412861122407041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1309572499261884701116382471748226831412813823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082F04LogArgument / pow2z q11EdgeS004G013082F04LogK)) = N3.frac (765993246221) 1099511627776 := root129_rdn_cert (765993246221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F04LogDown = N3.frac (765993246221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (765993246221 : Int) * 1099511627776 = (765993246221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082F04LogArgument / pow2z q11EdgeS004G013082F04LogK)) = q11EdgeS004G013082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F04LogUp_exact : rup (q11EdgeS004G013082F04LogArgument / pow2z q11EdgeS004G013082F04LogK) = q11EdgeS004G013082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F04LogArgument = N3.frac (1388281129615519226231151174030420448458123401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1992747654322246045893412861122407041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1388281129615519226231151174030420448458123401 : Int) * 1 * (1992747654322246045893412861122407041600000000 : Int) = (1388281129615519226231151174030420448458123401 : Int) * 31136682098785094467084575955037610025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F04LogArgument / pow2z q11EdgeS004G013082F04LogK) = N3.frac (1388281129615519226231151174030420448458123401) (1992747654322246045893412861122407041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1992747654322246045893412861122407041600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((765993246222 : Int)-1) * 1992747654322246045893412861122407041600000000 < (1388281129615519226231151174030420448458123401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683175155060361344777030389374180210187186175 rfl
  have hInt18 : (1388281129615519226231151174030420448458123401 : Int) * 1099511627776 ≤ (765993246222 : Int) * 1992747654322246045893412861122407041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1309572499261884701116382471748226831412813824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082F04LogArgument / pow2z q11EdgeS004G013082F04LogK)) = N3.frac (765993246222) 1099511627776 := root129_rup_cert (765993246222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F04LogUp = N3.frac (382996623111) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (765993246222 : Int) * 549755813888 = (382996623111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082F04LogArgument / pow2z q11EdgeS004G013082F04LogK)) = q11EdgeS004G013082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F04LogY_exact : logCoordinate q11EdgeS004G013082F04LogDown = q11EdgeS004G013082F04LogY := by
  have hBridge1 : q11EdgeS004G013082F04LogDown = N3.frac (765993246221) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((765993246221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-333518381555 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082F04LogDown - (1 : Rat)) = N3.frac (-333518381555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((765993246221 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1865504873997 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082F04LogDown + (1 : Rat)) = N3.frac (1865504873997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-333518381555 : Int) * 1099511627776 * (1865504873997 : Int) = (-333518381555 : Int) * 1099511627776 * (1865504873997 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082F04LogDown - (1 : Rat)) / (q11EdgeS004G013082F04LogDown + (1 : Rat))) = N3.frac (-333518381555) (1865504873997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082F04LogDown = ((q11EdgeS004G013082F04LogDown - (1 : Rat)) / (q11EdgeS004G013082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082F04LogDown = N3.frac (-333518381555) (1865504873997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt23 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-333518381555 : Int) * 1865504873997 = (-333518381555 : Int) * 1865504873997 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082F04LogDown = q11EdgeS004G013082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082F04LogH0 : Rat := ((39732609481963004915013566830769964154423277707072000771158545222978009290883176980547053410450317915632420847149507138714748 : Rat) / 39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773)
def q11EdgeS004G013082F04LogH1 : Rat := ((3838679091316505894749722786802637761903827126647964555321675271462485558962880827043512184112136239 : Rat) / 11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197)
def q11EdgeS004G013082F04LogH2 : Rat := ((3321391123859762722387351453514448525784135984579995595119248876231923911008 : Rat) / 16227030701817881116548032635076404269999301679947242448781625861444977860665)
def q11EdgeS004G013082F04LogH3 : Rat := ((136621239084430462219901788262881583145563278481191 : Rat) / 932558913340501090853064942030419171454817875822237)
def q11EdgeS004G013082F04LogH4 : Rat := ((4364700375720865599142036 : Rat) / 38281192783972191314316099)
def q11EdgeS004G013082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F04LogP1 : Rat := ((111234510835066564218025 : Rat) / 3480108434906562846756009)
def q11EdgeS004G013082F04LogP2 : Rat := ((12373116400716540873687254760396871279734900625 : Rat) / 12111154718707806374715129117278171057854777608081)
def q11EdgeS004G013082F04LogP3 : Rat := ((1376317550339043874395631305139711049677306895974602906564404208765625 : Rat) / 42148131693033457445579305545652998103894290077785045321510716523233708729)
def q11EdgeS004G013082F04LogP4 : Rat := ((153094009465680647271493631517353691461402452203303406757179202047994867743503377678625390625 : Rat) / 146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561)
def q11EdgeS004G013082F04LogP5 : Rat := ((17029337254694037102595166522010579506846338196593397795424592493836949440678236722142712759991793860758863291015625 : Rat) / 510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049)
def q11EdgeS004G013082F04LogP6 : Rat := ((1894249999371266569216356765951579656096610255984692983800512875424296020204677053589248674870645217592989303330519706684851208086181640625 : Rat) / 1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441)
theorem q11EdgeS004G013082F04LogH6_exact : hsum (q11EdgeS004G013082F04LogY ^ 2) 6 0 = q11EdgeS004G013082F04LogH6 := by
  have hBridge1 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt2 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge6 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge8 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082F04LogH5_exact : hsum (q11EdgeS004G013082F04LogY ^ 2) 5 1 = q11EdgeS004G013082F04LogH5 := by
  have hBridge1 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt2 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge6 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge8 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111234510835066564218025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3480108434906562846756009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH6)) = q11EdgeS004G013082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 5 0 q11EdgeS004G013082F04LogH6 q11EdgeS004G013082F04LogH5 q11EdgeS004G013082F04LogH6_exact hBridge32
theorem q11EdgeS004G013082F04LogH4_exact : hsum (q11EdgeS004G013082F04LogY ^ 2) 4 2 = q11EdgeS004G013082F04LogH4 := by
  have hBridge1 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt2 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge6 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge8 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F04LogH4 = N3.frac (4364700375720865599142036) (38281192783972191314316099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38281192783972191314316099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111234510835066564218025 : Int) * (1 : Int) * (38281192783972191314316099 : Int) = (111234510835066564218025 : Int) * 3480108434906562846756009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH5) = N3.frac (111234510835066564218025) (38281192783972191314316099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38281192783972191314316099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38281192783972191314316099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38281192783972191314316099 + (111234510835066564218025 : Int) * 9) * (38281192783972191314316099 : Int) = (4364700375720865599142036 : Int) * 9 * 38281192783972191314316099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH5)) = N3.frac (4364700375720865599142036) (38281192783972191314316099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38281192783972191314316099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38281192783972191314316099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4364700375720865599142036 : Int) * 38281192783972191314316099 = (4364700375720865599142036 : Int) * 38281192783972191314316099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH5)) = q11EdgeS004G013082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 4 1 q11EdgeS004G013082F04LogH5 q11EdgeS004G013082F04LogH4 q11EdgeS004G013082F04LogH5_exact hBridge32
theorem q11EdgeS004G013082F04LogH3_exact : hsum (q11EdgeS004G013082F04LogY ^ 2) 3 3 = q11EdgeS004G013082F04LogH3 := by
  have hBridge1 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt2 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge6 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge8 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F04LogH3 = N3.frac (136621239084430462219901788262881583145563278481191) (932558913340501090853064942030419171454817875822237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F04LogH4 = N3.frac (4364700375720865599142036) (38281192783972191314316099) := rfl
  have hInt19 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38281192783972191314316099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133222701905785870121866420290059881636402553688891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111234510835066564218025 : Int) * (4364700375720865599142036 : Int) * (133222701905785870121866420290059881636402553688891 : Int) = (485505311234941728290766853260243072737246398900 : Int) * 3480108434906562846756009 * 38281192783972191314316099 := rfl
  have hBridge23 : ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH4) = N3.frac (485505311234941728290766853260243072737246398900) (133222701905785870121866420290059881636402553688891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133222701905785870121866420290059881636402553688891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (932558913340501090853064942030419171454817875822237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133222701905785870121866420290059881636402553688891 + (485505311234941728290766853260243072737246398900 : Int) * 7) * (932558913340501090853064942030419171454817875822237 : Int) = (136621239084430462219901788262881583145563278481191 : Int) * 7 * 133222701905785870121866420290059881636402553688891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH4)) = N3.frac (136621239084430462219901788262881583145563278481191) (932558913340501090853064942030419171454817875822237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (932558913340501090853064942030419171454817875822237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (932558913340501090853064942030419171454817875822237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136621239084430462219901788262881583145563278481191 : Int) * 932558913340501090853064942030419171454817875822237 = (136621239084430462219901788262881583145563278481191 : Int) * 932558913340501090853064942030419171454817875822237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH4)) = q11EdgeS004G013082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 3 2 q11EdgeS004G013082F04LogH4 q11EdgeS004G013082F04LogH3 q11EdgeS004G013082F04LogH4_exact hBridge32
theorem q11EdgeS004G013082F04LogH2_exact : hsum (q11EdgeS004G013082F04LogY ^ 2) 2 4 = q11EdgeS004G013082F04LogH2 := by
  have hBridge1 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt2 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge6 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge8 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F04LogH2 = N3.frac (3321391123859762722387351453514448525784135984579995595119248876231923911008) (16227030701817881116548032635076404269999301679947242448781625861444977860665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F04LogH3 = N3.frac (136621239084430462219901788262881583145563278481191) (932558913340501090853064942030419171454817875822237) := rfl
  have hInt19 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (932558913340501090853064942030419171454817875822237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3245406140363576223309606527015280853999860335989448489756325172288995572133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111234510835066564218025 : Int) * (136621239084430462219901788262881583145563278481191 : Int) * (3245406140363576223309606527015280853999860335989448489756325172288995572133 : Int) = (15196996699237299815548985299833534356855129718109421072584740788585667775 : Int) * 3480108434906562846756009 * 932558913340501090853064942030419171454817875822237 := rfl
  have hBridge23 : ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH3) = N3.frac (15196996699237299815548985299833534356855129718109421072584740788585667775) (3245406140363576223309606527015280853999860335989448489756325172288995572133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3245406140363576223309606527015280853999860335989448489756325172288995572133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16227030701817881116548032635076404269999301679947242448781625861444977860665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3245406140363576223309606527015280853999860335989448489756325172288995572133 + (15196996699237299815548985299833534356855129718109421072584740788585667775 : Int) * 5) * (16227030701817881116548032635076404269999301679947242448781625861444977860665 : Int) = (3321391123859762722387351453514448525784135984579995595119248876231923911008 : Int) * 5 * 3245406140363576223309606527015280853999860335989448489756325172288995572133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH3)) = N3.frac (3321391123859762722387351453514448525784135984579995595119248876231923911008) (16227030701817881116548032635076404269999301679947242448781625861444977860665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16227030701817881116548032635076404269999301679947242448781625861444977860665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16227030701817881116548032635076404269999301679947242448781625861444977860665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3321391123859762722387351453514448525784135984579995595119248876231923911008 : Int) * 16227030701817881116548032635076404269999301679947242448781625861444977860665 = (3321391123859762722387351453514448525784135984579995595119248876231923911008 : Int) * 16227030701817881116548032635076404269999301679947242448781625861444977860665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH3)) = q11EdgeS004G013082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 2 3 q11EdgeS004G013082F04LogH3 q11EdgeS004G013082F04LogH2 q11EdgeS004G013082F04LogH3_exact hBridge32
theorem q11EdgeS004G013082F04LogH1_exact : hsum (q11EdgeS004G013082F04LogY ^ 2) 1 5 = q11EdgeS004G013082F04LogH1 := by
  have hBridge1 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt2 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge6 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge8 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F04LogH1 = N3.frac (3838679091316505894749722786802637761903827126647964555321675271462485558962880827043512184112136239) (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F04LogH2 = N3.frac (3321391123859762722387351453514448525784135984579995595119248876231923911008) (16227030701817881116548032635076404269999301679947242448781625861444977860665) := rfl
  have hInt19 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16227030701817881116548032635076404269999301679947242448781625861444977860665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111234510835066564218025 : Int) * (3321391123859762722387351453514448525784135984579995595119248876231923911008 : Int) * (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 : Int) = (73890663390894537873367968669656736516207857490406969602261638621025714311997337959071509441903840 : Int) * 3480108434906562846756009 * 16227030701817881116548032635076404269999301679947242448781625861444977860665 := rfl
  have hBridge23 : ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH2) = N3.frac (73890663390894537873367968669656736516207857490406969602261638621025714311997337959071509441903840) (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 + (73890663390894537873367968669656736516207857490406969602261638621025714311997337959071509441903840 : Int) * 3) * (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 : Int) = (3838679091316505894749722786802637761903827126647964555321675271462485558962880827043512184112136239 : Int) * 3 * 11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH2)) = N3.frac (3838679091316505894749722786802637761903827126647964555321675271462485558962880827043512184112136239) (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3838679091316505894749722786802637761903827126647964555321675271462485558962880827043512184112136239 : Int) * 11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 = (3838679091316505894749722786802637761903827126647964555321675271462485558962880827043512184112136239 : Int) * 11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH2)) = q11EdgeS004G013082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 1 4 q11EdgeS004G013082F04LogH2 q11EdgeS004G013082F04LogH1 q11EdgeS004G013082F04LogH2_exact hBridge32
theorem q11EdgeS004G013082F04LogH0_exact : hsum (q11EdgeS004G013082F04LogY ^ 2) 0 6 = q11EdgeS004G013082F04LogH0 := by
  have hBridge1 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt2 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge6 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge8 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F04LogH0 = N3.frac (39732609481963004915013566830769964154423277707072000771158545222978009290883176980547053410450317915632420847149507138714748) (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F04LogH1 = N3.frac (3838679091316505894749722786802637761903827126647964555321675271462485558962880827043512184112136239) (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197) := rfl
  have hInt19 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111234510835066564218025 : Int) * (3838679091316505894749722786802637761903827126647964555321675271462485558962880827043512184112136239 : Int) * (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 : Int) = (426993590975389348035841809724503723383460450119718394947564949293928320371265478667940536252329349993226633742661299507975 : Int) * 3480108434906562846756009 * 11294365283776834070629064454398943076162857807472672757158240898524379533952650467253322024010697197 := rfl
  have hBridge23 : ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH1) = N3.frac (426993590975389348035841809724503723383460450119718394947564949293928320371265478667940536252329349993226633742661299507975) (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 + (426993590975389348035841809724503723383460450119718394947564949293928320371265478667940536252329349993226633742661299507975 : Int) * 1) * (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 : Int) = (39732609481963004915013566830769964154423277707072000771158545222978009290883176980547053410450317915632420847149507138714748 : Int) * 1 * 39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH1)) = N3.frac (39732609481963004915013566830769964154423277707072000771158545222978009290883176980547053410450317915632420847149507138714748) (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39732609481963004915013566830769964154423277707072000771158545222978009290883176980547053410450317915632420847149507138714748 : Int) * 39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 = (39732609481963004915013566830769964154423277707072000771158545222978009290883176980547053410450317915632420847149507138714748 : Int) * 39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F04LogY ^ 2) * q11EdgeS004G013082F04LogH1)) = q11EdgeS004G013082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 0 5 q11EdgeS004G013082F04LogH1 q11EdgeS004G013082F04LogH0 q11EdgeS004G013082F04LogH1_exact hBridge32
theorem q11EdgeS004G013082F04LogP0_exact : (q11EdgeS004G013082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F04LogP0 := by
  have hBridge1 : q11EdgeS004G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082F04LogP1_exact : (q11EdgeS004G013082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F04LogP1 := by
  have hBridge1 : q11EdgeS004G013082F04LogP1 = N3.frac (111234510835066564218025) (3480108434906562846756009) := rfl
  have hBridge2 : q11EdgeS004G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt4 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge8 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge10 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (111234510835066564218025 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1 * 3480108434906562846756009 := rfl
  have hBridge15 : (q11EdgeS004G013082F04LogP0 * (q11EdgeS004G013082F04LogY ^ 2)) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111234510835066564218025 : Int) * 3480108434906562846756009 = (111234510835066564218025 : Int) * 3480108434906562846756009 := rfl
  have hBridge19 : (q11EdgeS004G013082F04LogP0 * (q11EdgeS004G013082F04LogY ^ 2)) = q11EdgeS004G013082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 0 q11EdgeS004G013082F04LogP0 q11EdgeS004G013082F04LogP1 q11EdgeS004G013082F04LogP0_exact hBridge19
theorem q11EdgeS004G013082F04LogP2_exact : (q11EdgeS004G013082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F04LogP2 := by
  have hBridge1 : q11EdgeS004G013082F04LogP2 = N3.frac (12373116400716540873687254760396871279734900625) (12111154718707806374715129117278171057854777608081) := rfl
  have hBridge2 : q11EdgeS004G013082F04LogP1 = N3.frac (111234510835066564218025) (3480108434906562846756009) := rfl
  have hBridge3 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt4 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge8 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge10 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge9.trans hBridge8
  have hInt11 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12111154718707806374715129117278171057854777608081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111234510835066564218025 : Int) * (111234510835066564218025 : Int) * (12111154718707806374715129117278171057854777608081 : Int) = (12373116400716540873687254760396871279734900625 : Int) * 3480108434906562846756009 * 3480108434906562846756009 := rfl
  have hBridge15 : (q11EdgeS004G013082F04LogP1 * (q11EdgeS004G013082F04LogY ^ 2)) = N3.frac (12373116400716540873687254760396871279734900625) (12111154718707806374715129117278171057854777608081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12111154718707806374715129117278171057854777608081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12111154718707806374715129117278171057854777608081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12373116400716540873687254760396871279734900625 : Int) * 12111154718707806374715129117278171057854777608081 = (12373116400716540873687254760396871279734900625 : Int) * 12111154718707806374715129117278171057854777608081 := rfl
  have hBridge19 : (q11EdgeS004G013082F04LogP1 * (q11EdgeS004G013082F04LogY ^ 2)) = q11EdgeS004G013082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 1 q11EdgeS004G013082F04LogP1 q11EdgeS004G013082F04LogP2 q11EdgeS004G013082F04LogP1_exact hBridge19
theorem q11EdgeS004G013082F04LogP3_exact : (q11EdgeS004G013082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F04LogP3 := by
  have hBridge1 : q11EdgeS004G013082F04LogP3 = N3.frac (1376317550339043874395631305139711049677306895974602906564404208765625) (42148131693033457445579305545652998103894290077785045321510716523233708729) := rfl
  have hBridge2 : q11EdgeS004G013082F04LogP2 = N3.frac (12373116400716540873687254760396871279734900625) (12111154718707806374715129117278171057854777608081) := rfl
  have hBridge3 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt4 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge8 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge10 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge9.trans hBridge8
  have hInt11 : (12111154718707806374715129117278171057854777608081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42148131693033457445579305545652998103894290077785045321510716523233708729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12373116400716540873687254760396871279734900625 : Int) * (111234510835066564218025 : Int) * (42148131693033457445579305545652998103894290077785045321510716523233708729 : Int) = (1376317550339043874395631305139711049677306895974602906564404208765625 : Int) * 12111154718707806374715129117278171057854777608081 * 3480108434906562846756009 := rfl
  have hBridge15 : (q11EdgeS004G013082F04LogP2 * (q11EdgeS004G013082F04LogY ^ 2)) = N3.frac (1376317550339043874395631305139711049677306895974602906564404208765625) (42148131693033457445579305545652998103894290077785045321510716523233708729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42148131693033457445579305545652998103894290077785045321510716523233708729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42148131693033457445579305545652998103894290077785045321510716523233708729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1376317550339043874395631305139711049677306895974602906564404208765625 : Int) * 42148131693033457445579305545652998103894290077785045321510716523233708729 = (1376317550339043874395631305139711049677306895974602906564404208765625 : Int) * 42148131693033457445579305545652998103894290077785045321510716523233708729 := rfl
  have hBridge19 : (q11EdgeS004G013082F04LogP2 * (q11EdgeS004G013082F04LogY ^ 2)) = q11EdgeS004G013082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 2 q11EdgeS004G013082F04LogP2 q11EdgeS004G013082F04LogP3 q11EdgeS004G013082F04LogP2_exact hBridge19
theorem q11EdgeS004G013082F04LogP4_exact : (q11EdgeS004G013082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F04LogP4 := by
  have hBridge1 : q11EdgeS004G013082F04LogP4 = N3.frac (153094009465680647271493631517353691461402452203303406757179202047994867743503377678625390625) (146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561) := rfl
  have hBridge2 : q11EdgeS004G013082F04LogP3 = N3.frac (1376317550339043874395631305139711049677306895974602906564404208765625) (42148131693033457445579305545652998103894290077785045321510716523233708729) := rfl
  have hBridge3 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt4 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge8 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge10 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge9.trans hBridge8
  have hInt11 : (42148131693033457445579305545652998103894290077785045321510716523233708729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1376317550339043874395631305139711049677306895974602906564404208765625 : Int) * (111234510835066564218025 : Int) * (146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561 : Int) = (153094009465680647271493631517353691461402452203303406757179202047994867743503377678625390625 : Int) * 42148131693033457445579305545652998103894290077785045321510716523233708729 * 3480108434906562846756009 := rfl
  have hBridge15 : (q11EdgeS004G013082F04LogP3 * (q11EdgeS004G013082F04LogY ^ 2)) = N3.frac (153094009465680647271493631517353691461402452203303406757179202047994867743503377678625390625) (146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153094009465680647271493631517353691461402452203303406757179202047994867743503377678625390625 : Int) * 146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561 = (153094009465680647271493631517353691461402452203303406757179202047994867743503377678625390625 : Int) * 146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561 := rfl
  have hBridge19 : (q11EdgeS004G013082F04LogP3 * (q11EdgeS004G013082F04LogY ^ 2)) = q11EdgeS004G013082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 3 q11EdgeS004G013082F04LogP3 q11EdgeS004G013082F04LogP4 q11EdgeS004G013082F04LogP3_exact hBridge19
theorem q11EdgeS004G013082F04LogP5_exact : (q11EdgeS004G013082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F04LogP5 := by
  have hBridge1 : q11EdgeS004G013082F04LogP5 = N3.frac (17029337254694037102595166522010579506846338196593397795424592493836949440678236722142712759991793860758863291015625) (510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049) := rfl
  have hBridge2 : q11EdgeS004G013082F04LogP4 = N3.frac (153094009465680647271493631517353691461402452203303406757179202047994867743503377678625390625) (146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561) := rfl
  have hBridge3 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt4 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge8 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge10 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge9.trans hBridge8
  have hInt11 : (146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153094009465680647271493631517353691461402452203303406757179202047994867743503377678625390625 : Int) * (111234510835066564218025 : Int) * (510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049 : Int) = (17029337254694037102595166522010579506846338196593397795424592493836949440678236722142712759991793860758863291015625 : Int) * 146680068620478364553624213693492767222894257239904841002055076604212721220164291782510675636502561 * 3480108434906562846756009 := rfl
  have hBridge15 : (q11EdgeS004G013082F04LogP4 * (q11EdgeS004G013082F04LogY ^ 2)) = N3.frac (17029337254694037102595166522010579506846338196593397795424592493836949440678236722142712759991793860758863291015625) (510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17029337254694037102595166522010579506846338196593397795424592493836949440678236722142712759991793860758863291015625 : Int) * 510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049 = (17029337254694037102595166522010579506846338196593397795424592493836949440678236722142712759991793860758863291015625 : Int) * 510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049 := rfl
  have hBridge19 : (q11EdgeS004G013082F04LogP4 * (q11EdgeS004G013082F04LogY ^ 2)) = q11EdgeS004G013082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 4 q11EdgeS004G013082F04LogP4 q11EdgeS004G013082F04LogP5 q11EdgeS004G013082F04LogP4_exact hBridge19
theorem q11EdgeS004G013082F04LogP6_exact : (q11EdgeS004G013082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F04LogP6 := by
  have hBridge1 : q11EdgeS004G013082F04LogP6 = N3.frac (1894249999371266569216356765951579656096610255984692983800512875424296020204677053589248674870645217592989303330519706684851208086181640625) (1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441) := rfl
  have hBridge2 : q11EdgeS004G013082F04LogP5 = N3.frac (17029337254694037102595166522010579506846338196593397795424592493836949440678236722142712759991793860758863291015625) (510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049) := rfl
  have hBridge3 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hInt4 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge8 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge10 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge9.trans hBridge8
  have hInt11 : (510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17029337254694037102595166522010579506846338196593397795424592493836949440678236722142712759991793860758863291015625 : Int) * (111234510835066564218025 : Int) * (1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441 : Int) = (1894249999371266569216356765951579656096610255984692983800512875424296020204677053589248674870645217592989303330519706684851208086181640625 : Int) * 510462544038800202168541883390200784818698925414964706184558185372520532084570279245183284080493357995314210563725270639049 * 3480108434906562846756009 := rfl
  have hBridge15 : (q11EdgeS004G013082F04LogP5 * (q11EdgeS004G013082F04LogY ^ 2)) = N3.frac (1894249999371266569216356765951579656096610255984692983800512875424296020204677053589248674870645217592989303330519706684851208086181640625) (1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1894249999371266569216356765951579656096610255984692983800512875424296020204677053589248674870645217592989303330519706684851208086181640625 : Int) * 1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441 = (1894249999371266569216356765951579656096610255984692983800512875424296020204677053589248674870645217592989303330519706684851208086181640625 : Int) * 1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441 := rfl
  have hBridge19 : (q11EdgeS004G013082F04LogP5 * (q11EdgeS004G013082F04LogY ^ 2)) = q11EdgeS004G013082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04LogY ^ 2) 5 q11EdgeS004G013082F04LogP5 q11EdgeS004G013082F04LogP6 q11EdgeS004G013082F04LogP5_exact hBridge19
def q11EdgeS004G013082F04LogPositive : QI := ⟨((4175323993531 : Rat) / 1099511627776), ((130478874825 : Rat) / 34359738368)⟩
theorem q11EdgeS004G013082F04LogPositive_exact : logPos q11EdgeS004G013082F04LogArgument q11EdgeS004G013082F04LogK = q11EdgeS004G013082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082F04LogArgument q11EdgeS004G013082F04LogK q11EdgeS004G013082F04LogDown q11EdgeS004G013082F04LogUp q11EdgeS004G013082F04LogY q11EdgeS004G013082F04LogH0 q11EdgeS004G013082F04LogP6 q11EdgeS004G013082F04LogPositive
    q11EdgeS004G013082F04LogDown_exact q11EdgeS004G013082F04LogUp_exact q11EdgeS004G013082F04LogY_exact q11EdgeS004G013082F04LogH0_exact q11EdgeS004G013082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F04LogDown = N3.frac (765993246221) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082F04LogUp = N3.frac (382996623111) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082F04LogY = N3.frac (-333518381555) (1865504873997) := rfl
  have hBridge7 : q11EdgeS004G013082F04LogH0 = N3.frac (39732609481963004915013566830769964154423277707072000771158545222978009290883176980547053410450317915632420847149507138714748) (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773) := rfl
  have hBridge8 : q11EdgeS004G013082F04LogP6 = N3.frac (1894249999371266569216356765951579656096610255984692983800512875424296020204677053589248674870645217592989303330519706684851208086181640625) (1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (765993246221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765993246220 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1865504873997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865504873996 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-333518381555 : Int) * 1 < (0 : Int) * 1865504873997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333518381554 rfl
  have hBridge16 : q11EdgeS004G013082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G013082F04LogY) = N3.frac (333518381555) (1865504873997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-333518381555) (1865504873997))
  have hInt18 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-333518381555 : Int) * (39732609481963004915013566830769964154423277707072000771158545222978009290883176980547053410450317915632420847149507138714748 : Int) * (73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 : Int) = (-13251555609381148363639835130266229019288615675280965075052509925075902256051110403128684971977533154956946035227945656020061635769673140 : Int) * 1865504873997 * 39305615890987615566977725021045460431039817256952282376210980273684080970511911501879112874197988565639194213406845839206773 := rfl
  have hBridge22 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0) = N3.frac (-13251555609381148363639835130266229019288615675280965075052509925075902256051110403128684971977533154956946035227945656020061635769673140) (73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13251555609381148363639835130266229019288615675280965075052509925075902256051110403128684971977533154956946035227945656020061635769673140 : Int) * (73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 : Int) = (-26503111218762296727279670260532458038577231350561930150105019850151804512102220806257369943955066309913892070455891312040123271539346280 : Int) * 1 * 73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) = N3.frac (-26503111218762296727279670260532458038577231350561930150105019850151804512102220806257369943955066309913892070455891312040123271539346280) (73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3314004125710501091220406256845253658839327035001781200186494461459546885902086806867399309984360159526821643817911592803524266549077816206197011008890447047677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (333518381555 : Int) * (1894249999371266569216356765951579656096610255984692983800512875424296020204677053589248674870645217592989303330519706684851208086181640625 : Int) * (3314004125710501091220406256845253658839327035001781200186494461459546885902086806867399309984360159526821643817911592803524266549077816206197011008890447047677 : Int) = (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875 : Int) * 1865504873997 * 1776465005213291383893777021028000267718631023959971220776544792410913057887470062992213720784594852089984637785610817287460541365993878304010795441 := rfl
  have hBridge32 : ((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) = N3.frac (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875) (3314004125710501091220406256845253658839327035001781200186494461459546885902086806867399309984360159526821643817911592803524266549077816206197011008890447047677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1865504873997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-333518381555 : Int) * (-333518381555 : Int) * (3480108434906562846756009 : Int) = (111234510835066564218025 : Int) * 1865504873997 * 1865504873997 := rfl
  have hBridge37 : (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) = N3.frac (111234510835066564218025) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G013082F04LogY ^ 2) = (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogY) := pow_two q11EdgeS004G013082F04LogY
  have hBridge39 : (q11EdgeS004G013082F04LogY ^ 2) = N3.frac (111234510835066564218025) (3480108434906562846756009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3480108434906562846756009 - (111234510835066564218025 : Int) * 1) * (3480108434906562846756009 : Int) = (3368873924071496282537984 : Int) * 1 * 3480108434906562846756009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2)) = N3.frac (3368873924071496282537984) (3480108434906562846756009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3314004125710501091220406256845253658839327035001781200186494461459546885902086806867399309984360159526821643817911592803524266549077816206197011008890447047677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3480108434906562846756009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3208078797599655202904599142803446068629233148666471080622799298630828318246561536437156174388173513283481471890130873564949369581225639257004656699274902372352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3368873924071496282537984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875 : Int) * 3480108434906562846756009 * (3208078797599655202904599142803446068629233148666471080622799298630828318246561536437156174388173513283481471890130873564949369581225639257004656699274902372352 : Int) = (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875 : Int) * 3314004125710501091220406256845253658839327035001781200186494461459546885902086806867399309984360159526821643817911592803524266549077816206197011008890447047677 * (3368873924071496282537984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))) = N3.frac (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875) (3208078797599655202904599142803446068629233148666471080622799298630828318246561536437156174388173513283481471890130873564949369581225639257004656699274902372352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3208078797599655202904599142803446068629233148666471080622799298630828318246561536437156174388173513283481471890130873564949369581225639257004656699274902372352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1604039398799827601452299571401723034314616574333235540311399649315414159123280768218578087194086756641740735945065436782474684790612819628502328349637451186176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875 : Int) * (1604039398799827601452299571401723034314616574333235540311399649315414159123280768218578087194086756641740735945065436782474684790612819628502328349637451186176 : Int) = (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875 : Int) * 1 * 3208078797599655202904599142803446068629233148666471080622799298630828318246561536437156174388173513283481471890130873564949369581225639257004656699274902372352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2)))) = N3.frac (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875) (1604039398799827601452299571401723034314616574333235540311399649315414159123280768218578087194086756641740735945065436782474684790612819628502328349637451186176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G013082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G013082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G013082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G013082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((382996623111 : Int) * 1099511627776 - (765993246221 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G013082F04LogUp - q11EdgeS004G013082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (765993246221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (765993246221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (765993246221 : Int) = (1 : Int) * 1099511627776 * (765993246221 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G013082F04LogUp - q11EdgeS004G013082F04LogDown) / q11EdgeS004G013082F04LogDown) = N3.frac (1) (765993246221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1604039398799827601452299571401723034314616574333235540311399649315414159123280768218578087194086756641740735945065436782474684790612819628502328349637451186176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17644433386798103615975295285418953377460782317665590943425396142469555750356088450404358959134954323059148095395719804607221532696741015913525611846011963047936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26503111218762296727279670260532458038577231350561930150105019850151804512102220806257369943955066309913892070455891312040123271539346280 : Int) * 1604039398799827601452299571401723034314616574333235540311399649315414159123280768218578087194086756641740735945065436782474684790612819628502328349637451186176 - (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875 : Int) * 73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681) * (17644433386798103615975295285418953377460782317665590943425396142469555750356088450404358959134954323059148095395719804607221532696741015913525611846011963047936 : Int) = (-6377545742067655915039172191070823916930798895548837764748430845064657039170874843705728380245626565667339783570949831785563235964327204572340703854362070326305 : Int) * 73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 * 1604039398799827601452299571401723034314616574333235540311399649315414159123280768218578087194086756641740735945065436782474684790612819628502328349637451186176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))))) = N3.frac (-6377545742067655915039172191070823916930798895548837764748430845064657039170874843705728380245626565667339783570949831785563235964327204572340703854362070326305) (17644433386798103615975295285418953377460782317665590943425396142469555750356088450404358959134954323059148095395719804607221532696741015913525611846011963047936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G013082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17644433386798103615975295285418953377460782317665590943425396142469555750356088450404358959134954323059148095395719804607221532696741015913525611846011963047936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8413521474265147979724547999104954422693625601609034988129327841982629656961483216478518943374135171441625640580997373870478407238359935719263845370298368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6377545742067655915039172191070823916930798895548837764748430845064657039170874843705728380245626565667339783570949831785563235964327204572340703854362070326305 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 17644433386798103615975295285418953377460782317665590943425396142469555750356088450404358959134954323059148095395719804607221532696741015913525611846011963047936) * (8413521474265147979724547999104954422693625601609034988129327841982629656961483216478518943374135171441625640580997373870478407238359935719263845370298368000000000000000000000 : Int) = (31949801342846669608629778529357200418868467861874209976174133610654910132983802338828281681488074980691124635742966612638955972895225733434525246571516402299002511292000085611 : Int) * 17644433386798103615975295285418953377460782317665590943425396142469555750356088450404358959134954323059148095395719804607221532696741015913525611846011963047936 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))))) + ((q11EdgeS004G013082F04LogK : Rat) * L2.lo)) = N3.frac (31949801342846669608629778529357200418868467861874209976174133610654910132983802338828281681488074980691124635742966612638955972895225733434525246571516402299002511292000085611) (8413521474265147979724547999104954422693625601609034988129327841982629656961483216478518943374135171441625640580997373870478407238359935719263845370298368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1604039398799827601452299571401723034314616574333235540311399649315414159123280768218578087194086756641740735945065436782474684790612819628502328349637451186176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26503111218762296727279670260532458038577231350561930150105019850151804512102220806257369943955066309913892070455891312040123271539346280 : Int) * 1604039398799827601452299571401723034314616574333235540311399649315414159123280768218578087194086756641740735945065436782474684790612819628502328349637451186176 + (631767194050864593735516693213644776397004941297629056810710887190450542583891470754532221791285991950214605161221903810564889356889829741004638671875 : Int) * 73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681) * (5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312 : Int) = (-2125848576056259215306717042963152222076871271604909685400197198409672506993654302286705341215305895419682653555409506079560450710633212906921483184086673181685 : Int) * 73324818020091332666162256629491125834615783599620673706475028505746874045879568938900609491106859171573591764846149475366634787793981681 * 1604039398799827601452299571401723034314616574333235540311399649315414159123280768218578087194086756641740735945065436782474684790612819628502328349637451186176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))))) = N3.frac (-2125848576056259215306717042963152222076871271604909685400197198409672506993654302286705341215305895419682653555409506079560450710633212906921483184086673181685) (5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (765993246221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2125848576056259215306717042963152222076871271604909685400197198409672506993654302286705341215305895419682653555409506079560450710633212906921483184086673181685 : Int) * 765993246221 + (1 : Int) * 5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312) * (5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312 : Int) = (-2125848576048580978162178985948679728288145058738912995229419989685563162058087659767390227715337150826402137581724203722537508003598338904071324218923565108213 : Int) * 5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312 * 765993246221 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))))) + ((q11EdgeS004G013082F04LogUp - q11EdgeS004G013082F04LogDown) / q11EdgeS004G013082F04LogDown)) = N3.frac (-2125848576048580978162178985948679728288145058738912995229419989685563162058087659767390227715337150826402137581724203722537508003598338904071324218923565108213) (5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G013082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2804507158088382659908182666368318140897875200536344996043109280660876552320494405492839647791378390480541880193665791290159469079453311906421281790099456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2125848576048580978162178985948679728288145058738912995229419989685563162058087659767390227715337150826402137581724203722537508003598338904071324218923565108213 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312) * (2804507158088382659908182666368318140897875200536344996043109280660876552320494405492839647791378390480541880193665791290159469079453311906421281790099456000000000000000000000 : Int) = (10649933783161718343692725362133039621765305297296815824393983240090390395142938500044629353920273950226610968379691579212398115316243957521351424899374737296311834372221094023 : Int) * 5881477795599367871991765095139651125820260772555196981141798714156518583452029483468119653044984774353049365131906601535740510898913671971175203948670654349312 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))))) + ((q11EdgeS004G013082F04LogUp - q11EdgeS004G013082F04LogDown) / q11EdgeS004G013082F04LogDown)) + ((q11EdgeS004G013082F04LogK : Rat) * L2.hi)) = N3.frac (10649933783161718343692725362133039621765305297296815824393983240090390395142938500044629353920273950226610968379691579212398115316243957521351424899374737296311834372221094023) (2804507158088382659908182666368318140897875200536344996043109280660876552320494405492839647791378390480541880193665791290159469079453311906421281790099456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8413521474265147979724547999104954422693625601609034988129327841982629656961483216478518943374135171441625640580997373870478407238359935719263845370298368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4175323993531 : Int) * 8413521474265147979724547999104954422693625601609034988129327841982629656961483216478518943374135171441625640580997373870478407238359935719263845370298368000000000000000000000 ≤ (31949801342846669608629778529357200418868467861874209976174133610654910132983802338828281681488074980691124635742966612638955972895225733434525246571516402299002511292000085611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5588048690820278783117121727448661840876555089989518788033077686600438930799178832867172075384505644508281265969963091254237845409149236637915317687662443778834976881965531136 rfl
  have hInt115 : (31949801342846669608629778529357200418868467861874209976174133610654910132983802338828281681488074980691124635742966612638955972895225733434525246571516402299002511292000085611 : Int) * 1099511627776 < ((4175323993531 : Int)+1) * 8413521474265147979724547999104954422693625601609034988129327841982629656961483216478518943374135171441625640580997373870478407238359935719263845370298368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2825472783444869196607426271656292581817070511619516200096250155382190726162304383611346867989629526933344374611034282616240561829210699081348527682635924221165023118034468863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))))) + ((q11EdgeS004G013082F04LogK : Rat) * L2.lo))) = N3.frac (4175323993531) 1099511627776 := root129_rdn_cert (4175323993531 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2804507158088382659908182666368318140897875200536344996043109280660876552320494405492839647791378390480541880193665791290159469079453311906421281790099456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4175323994400 : Int)-1) * 2804507158088382659908182666368318140897875200536344996043109280660876552320494405492839647791378390480541880193665791290159469079453311906421281790099456000000000000000000000 < (10649933783161718343692725362133039621765305297296815824393983240090390395142938500044629353920273950226610968379691579212398115316243957521351424899374737296311834372221094023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581107277385480562717007000544219437202443646472989723609115779481740803034225165977298366242949618827998092592197753401816980276771485348912691883255307893322165792274382847 rfl
  have hInt119 : (10649933783161718343692725362133039621765305297296815824393983240090390395142938500044629353920273950226610968379691579212398115316243957521351424899374737296311834372221094023 : Int) * 1099511627776 ≤ (4175323994400 : Int) * 2804507158088382659908182666368318140897875200536344996043109280660876552320494405492839647791378390480541880193665791290159469079453311906421281790099456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223399880702902097191175665824098703695431554063355272433993501179135749286269239515541281548428771652543787601468037888342488802681826557508589906844148106677834207725617152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))))) + ((q11EdgeS004G013082F04LogUp - q11EdgeS004G013082F04LogDown) / q11EdgeS004G013082F04LogDown)) + ((q11EdgeS004G013082F04LogK : Rat) * L2.hi))) = N3.frac (4175323994400) 1099511627776 := root129_rup_cert (4175323994400 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G013082F04LogPositive.lo = N3.frac (4175323993531) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G013082F04LogPositive.hi = N3.frac (130478874825) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4175323993531 : Int) * 1099511627776 = (4175323993531 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))))) + ((q11EdgeS004G013082F04LogK : Rat) * L2.lo))) = q11EdgeS004G013082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4175323994400 : Int) * 34359738368 = (130478874825 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G013082F04LogY * q11EdgeS004G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F04LogY) * q11EdgeS004G013082F04LogP6) / ((1 : Rat) - (q11EdgeS004G013082F04LogY ^ 2))))) + ((q11EdgeS004G013082F04LogUp - q11EdgeS004G013082F04LogDown) / q11EdgeS004G013082F04LogDown)) + ((q11EdgeS004G013082F04LogK : Rat) * L2.hi))) = q11EdgeS004G013082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G013082F04LogValue : QI := ⟨((4175323993531 : Rat) / 1099511627776), ((130478874825 : Rat) / 34359738368)⟩
theorem q11EdgeS004G013082F04LogValue_exact : logI q11EdgeS004G013082F04LogArgument = q11EdgeS004G013082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082F04LogArgument q11EdgeS004G013082F04LogK q11EdgeS004G013082F04LogPositive q11EdgeS004G013082F04LogValue q11EdgeS004G013082F04LogK_exact q11EdgeS004G013082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F04LogArgument = N3.frac (1388281129615519226231151174030420448458123401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (1388281129615519226231151174030420448458123401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1388281129615519226231151174030420448458123400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F04LogPositive.lo = N3.frac (4175323993531) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G013082F04LogPositive.hi = N3.frac (130478874825) (34359738368) := rfl
  have hBridge11 : q11EdgeS004G013082F04LogValue.lo = N3.frac (4175323993531) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G013082F04LogValue.hi = N3.frac (130478874825) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4175323993531 : Int) * 1099511627776 = (4175323993531 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G013082F04LogPositive.lo = q11EdgeS004G013082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (130478874825 : Int) * 34359738368 = (130478874825 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS004G013082F04LogPositive.hi = q11EdgeS004G013082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082F04AtanMagnitude : Rat := ((37054993952555203039549 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082F04AtanReduced : Rat := ((3899814456050000000000 : Rat) / 37054993952555203039549)
def q11EdgeS004G013082F04AtanRatio : Rat := ((3899814456050000000000 : Rat) / 37054993952555203039549)
def q11EdgeS004G013082F04AtanDown : Rat := ((115716962363 : Rat) / 1099511627776)
def q11EdgeS004G013082F04AtanUp : Rat := ((28929240591 : Rat) / 274877906944)
def q11EdgeS004G013082F04AtanIndex : Nat := 0
theorem q11EdgeS004G013082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082F04AtanArgument = q11EdgeS004G013082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082F04AtanArgument = N3.frac (37054993952555203039549) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (37054993952555203039549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37054993952555203039549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082F04AtanMagnitude = N3.frac (37054993952555203039549) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37054993952555203039549 : Int) * 3899814456050000000000 = (37054993952555203039549 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082F04AtanArgument = q11EdgeS004G013082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082F04AtanMagnitude = q11EdgeS004G013082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G013082F04AtanMagnitude = N3.frac (37054993952555203039549) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (37054993952555203039549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33155179496505203039548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (37054993952555203039549 : Int) = (3899814456050000000000 : Int) * 1 * (37054993952555203039549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082F04AtanMagnitude) = N3.frac (3899814456050000000000) (37054993952555203039549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082F04AtanReduced = N3.frac (3899814456050000000000) (37054993952555203039549) := rfl
  have hInt14 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 37054993952555203039549 = (3899814456050000000000 : Int) * 37054993952555203039549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082F04AtanMagnitude) = q11EdgeS004G013082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082F04AtanIndex_exact : atIdx q11EdgeS004G013082F04AtanReduced = q11EdgeS004G013082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G013082F04AtanReduced = N3.frac (3899814456050000000000) (37054993952555203039549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (37054993952555203039549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37054993952555203039548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3899814456050000000000 : Int) * 8 < (1 : Int) * 37054993952555203039549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5856478304155203039548 rfl
  have hBridge13 : q11EdgeS004G013082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G013082F04AtanIndex]
theorem q11EdgeS004G013082F04AtanRatio_exact : (q11EdgeS004G013082F04AtanReduced - (q11EdgeS004G013082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082F04AtanReduced * ((q11EdgeS004G013082F04AtanIndex : Rat) / 4)) = q11EdgeS004G013082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G013082F04AtanReduced = N3.frac (3899814456050000000000) (37054993952555203039549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G013082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G013082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G013082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 1 - (0 : Int) * 37054993952555203039549) * (37054993952555203039549 : Int) = (3899814456050000000000 : Int) * 37054993952555203039549 * 1 := rfl
  have hBridge16 : (q11EdgeS004G013082F04AtanReduced - ((q11EdgeS004G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3899814456050000000000) (37054993952555203039549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 37054993952555203039549 * 1 := rfl
  have hBridge22 : (q11EdgeS004G013082F04AtanReduced * ((q11EdgeS004G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082F04AtanReduced * ((q11EdgeS004G013082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3899814456050000000000 : Int) * 1 * (37054993952555203039549 : Int) = (3899814456050000000000 : Int) * 37054993952555203039549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082F04AtanReduced - ((q11EdgeS004G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F04AtanReduced * ((q11EdgeS004G013082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3899814456050000000000) (37054993952555203039549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082F04AtanRatio = N3.frac (3899814456050000000000) (37054993952555203039549) := rfl
  have hInt35 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (37054993952555203039549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3899814456050000000000 : Int) * 37054993952555203039549 = (3899814456050000000000 : Int) * 37054993952555203039549 := rfl
  have hBridge38 : ((q11EdgeS004G013082F04AtanReduced - ((q11EdgeS004G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F04AtanReduced * ((q11EdgeS004G013082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082F04AtanDown_exact : rdn q11EdgeS004G013082F04AtanRatio = q11EdgeS004G013082F04AtanDown := by
  have hBridge1 : q11EdgeS004G013082F04AtanRatio = N3.frac (3899814456050000000000) (37054993952555203039549) := rfl
  have hInt2 : 0 < (37054993952555203039549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115716962363 : Int) * 37054993952555203039549 ≤ (3899814456050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26888473437485166505713 rfl
  have hInt4 : (3899814456050000000000 : Int) * 1099511627776 < ((115716962363 : Int)+1) * 37054993952555203039549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10166520515070036533835 rfl
  have hBridge5 : (rdn q11EdgeS004G013082F04AtanRatio) = N3.frac (115716962363) 1099511627776 := root129_rdn_cert (115716962363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115716962363 : Int) * 1099511627776 = (115716962363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082F04AtanRatio) = q11EdgeS004G013082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082F04AtanUp_exact : rup q11EdgeS004G013082F04AtanRatio = q11EdgeS004G013082F04AtanUp := by
  have hBridge1 : q11EdgeS004G013082F04AtanRatio = N3.frac (3899814456050000000000) (37054993952555203039549) := rfl
  have hInt2 : 0 < (37054993952555203039549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115716962364 : Int)-1) * 37054993952555203039549 < (3899814456050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26888473437485166505712 rfl
  have hInt4 : (3899814456050000000000 : Int) * 1099511627776 ≤ (115716962364 : Int) * 37054993952555203039549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10166520515070036533836 rfl
  have hBridge5 : (rup q11EdgeS004G013082F04AtanRatio) = N3.frac (115716962364) 1099511627776 := root129_rup_cert (115716962364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F04AtanUp = N3.frac (28929240591) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115716962364 : Int) * 274877906944 = (28929240591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082F04AtanRatio) = q11EdgeS004G013082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082F04AtanH0 : Rat := ((8914678623334208562929925832349283216929547435819309597673062144959346994850697749786339905977985015836612565689144000637213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G013082F04AtanH1 : Rat := ((2450798075283978455648590199560657505864694599589463766373392134572056920178992852835905128491896283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G013082F04AtanH2 : Rat := ((1214820507418095810446638431796707219738559929551848783699024093130938620013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G013082F04AtanH3 : Rat := ((143453480744614741701912204918218930491591293916879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G013082F04AtanH4 : Rat := ((13177670277354241294874015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G013082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F04AtanP1 : Rat := ((13390415378519958543769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G013082F04AtanP2 : Rat := ((179303224009303804645084164246602379088725361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G013082F04AtanP3 : Rat := ((2400944648192390724042407229002751501127159488389945993951938825609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G013082F04AtanP4 : Rat := ((32149646140130580336746093582396564904799249919415601907682184024785819208339827684580321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G013082F04AtanP5 : Rat := ((430497116088779349058940258250549437254601296424775246665136480269535013463274524435164549017535112763074569849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G013082F04AtanP6 : Rat := ((5764535203683682862465939313718894878793583773844091810522312385179097367050653856447386172212421131760688967544898197175842114220881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G013082F04AtanH6_exact : hsum (-q11EdgeS004G013082F04AtanDown ^ 2) 6 0 = q11EdgeS004G013082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge8 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (-13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082F04AtanH5_exact : hsum (-q11EdgeS004G013082F04AtanDown ^ 2) 5 1 = q11EdgeS004G013082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge8 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (-13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13390415378519958543769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH6)) = q11EdgeS004G013082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F04AtanDown ^ 2) 5 0 q11EdgeS004G013082F04AtanH6 q11EdgeS004G013082F04AtanH5 q11EdgeS004G013082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_853f379b22a8b7f8 : q11EdgeS004G013082F04AtanH4 = N3.frac (13177670277354241294874015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanH4_exact : hsum (-q11EdgeS004G013082F04AtanDown ^ 2) 4 2 = q11EdgeS004G013082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge8 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (-13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F04AtanH4 = N3.frac (13177670277354241294874015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_853f379b22a8b7f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13390415378519958543769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13390415378519958543769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH5) = N3.frac (-13390415378519958543769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13390415378519958543769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13177670277354241294874015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH5)) = N3.frac (13177670277354241294874015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13177670277354241294874015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13177670277354241294874015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH5)) = q11EdgeS004G013082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F04AtanDown ^ 2) 4 1 q11EdgeS004G013082F04AtanH5 q11EdgeS004G013082F04AtanH4 q11EdgeS004G013082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6278d595f21d728e : q11EdgeS004G013082F04AtanH3 = N3.frac (143453480744614741701912204918218930491591293916879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanH3_exact : hsum (-q11EdgeS004G013082F04AtanDown ^ 2) 3 3 = q11EdgeS004G013082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge8 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (-13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F04AtanH3 = N3.frac (143453480744614741701912204918218930491591293916879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6278d595f21d728e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F04AtanH4 = N3.frac (13177670277354241294874015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_853f379b22a8b7f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13390415378519958543769 : Int) * (13177670277354241294874015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-176454478734949600036084788670441207763718262535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH4) = N3.frac (-176454478734949600036084788670441207763718262535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-176454478734949600036084788670441207763718262535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143453480744614741701912204918218930491591293916879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH4)) = N3.frac (143453480744614741701912204918218930491591293916879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143453480744614741701912204918218930491591293916879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143453480744614741701912204918218930491591293916879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH4)) = q11EdgeS004G013082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F04AtanDown ^ 2) 3 2 q11EdgeS004G013082F04AtanH4 q11EdgeS004G013082F04AtanH3 q11EdgeS004G013082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b3173594a26b90a : q11EdgeS004G013082F04AtanH2 = N3.frac (1214820507418095810446638431796707219738559929551848783699024093130938620013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanH2_exact : hsum (-q11EdgeS004G013082F04AtanDown ^ 2) 2 4 = q11EdgeS004G013082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge8 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (-13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F04AtanH2 = N3.frac (1214820507418095810446638431796707219738559929551848783699024093130938620013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b3173594a26b90a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F04AtanH3 = N3.frac (143453480744614741701912204918218930491591293916879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6278d595f21d728e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13390415378519958543769 : Int) * (143453480744614741701912204918218930491591293916879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1920901694664905990917347243627062345977282196591030855849800872969376951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH3) = N3.frac (-1920901694664905990917347243627062345977282196591030855849800872969376951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1920901694664905990917347243627062345977282196591030855849800872969376951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214820507418095810446638431796707219738559929551848783699024093130938620013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH3)) = N3.frac (1214820507418095810446638431796707219738559929551848783699024093130938620013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214820507418095810446638431796707219738559929551848783699024093130938620013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214820507418095810446638431796707219738559929551848783699024093130938620013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH3)) = q11EdgeS004G013082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F04AtanDown ^ 2) 2 3 q11EdgeS004G013082F04AtanH3 q11EdgeS004G013082F04AtanH2 q11EdgeS004G013082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a685f501b0ad7dd9 : q11EdgeS004G013082F04AtanH1 = N3.frac (2450798075283978455648590199560657505864694599589463766373392134572056920178992852835905128491896283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanH1_exact : hsum (-q11EdgeS004G013082F04AtanDown ^ 2) 1 5 = q11EdgeS004G013082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge8 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (-13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F04AtanH1 = N3.frac (2450798075283978455648590199560657505864694599589463766373392134572056920178992852835905128491896283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a685f501b0ad7dd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F04AtanH2 = N3.frac (1214820507418095810446638431796707219738559929551848783699024093130938620013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b3173594a26b90a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13390415378519958543769 : Int) * (1214820507418095810446638431796707219738559929551848783699024093130938620013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16266951204672689517659871065175186501429123732470182915440922462606863097646982440616081919848997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH2) = N3.frac (-16266951204672689517659871065175186501429123732470182915440922462606863097646982440616081919848997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16266951204672689517659871065175186501429123732470182915440922462606863097646982440616081919848997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450798075283978455648590199560657505864694599589463766373392134572056920178992852835905128491896283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH2)) = N3.frac (2450798075283978455648590199560657505864694599589463766373392134572056920178992852835905128491896283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450798075283978455648590199560657505864694599589463766373392134572056920178992852835905128491896283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450798075283978455648590199560657505864694599589463766373392134572056920178992852835905128491896283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH2)) = q11EdgeS004G013082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F04AtanDown ^ 2) 1 4 q11EdgeS004G013082F04AtanH2 q11EdgeS004G013082F04AtanH1 q11EdgeS004G013082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9aa7e94ad527d754 : q11EdgeS004G013082F04AtanH0 = N3.frac (8914678623334208562929925832349283216929547435819309597673062144959346994850697749786339905977985015836612565689144000637213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanH0_exact : hsum (-q11EdgeS004G013082F04AtanDown ^ 2) 0 6 = q11EdgeS004G013082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge8 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (-13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F04AtanH0 = N3.frac (8914678623334208562929925832349283216929547435819309597673062144959346994850697749786339905977985015836612565689144000637213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9aa7e94ad527d754
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F04AtanH1 = N3.frac (2450798075283978455648590199560657505864694599589463766373392134572056920178992852835905128491896283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a685f501b0ad7dd9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13390415378519958543769 : Int) * (2450798075283978455648590199560657505864694599589463766373392134572056920178992852835905128491896283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32817204236929700227834098641152927622883136333949874285172525453997015437656989605381243137692570088791925196426063910627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH1) = N3.frac (-32817204236929700227834098641152927622883136333949874285172525453997015437656989605381243137692570088791925196426063910627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32817204236929700227834098641152927622883136333949874285172525453997015437656989605381243137692570088791925196426063910627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8914678623334208562929925832349283216929547435819309597673062144959346994850697749786339905977985015836612565689144000637213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH1)) = N3.frac (8914678623334208562929925832349283216929547435819309597673062144959346994850697749786339905977985015836612565689144000637213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8914678623334208562929925832349283216929547435819309597673062144959346994850697749786339905977985015836612565689144000637213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8914678623334208562929925832349283216929547435819309597673062144959346994850697749786339905977985015836612565689144000637213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F04AtanDown ^ 2)) * q11EdgeS004G013082F04AtanH1)) = q11EdgeS004G013082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F04AtanDown ^ 2) 0 5 q11EdgeS004G013082F04AtanH1 q11EdgeS004G013082F04AtanH0 q11EdgeS004G013082F04AtanH1_exact hBridge33
theorem q11EdgeS004G013082F04AtanP0_exact : (q11EdgeS004G013082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62ddbb249da19a96 : q11EdgeS004G013082F04AtanP1 = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanP1_exact : (q11EdgeS004G013082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G013082F04AtanP1 = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62ddbb249da19a96
  have hBridge2 : q11EdgeS004G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge10 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13390415378519958543769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F04AtanP0 * (q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13390415378519958543769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13390415378519958543769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F04AtanP0 * (q11EdgeS004G013082F04AtanDown ^ 2)) = q11EdgeS004G013082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04AtanDown ^ 2) 0 q11EdgeS004G013082F04AtanP0 q11EdgeS004G013082F04AtanP1 q11EdgeS004G013082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_07d1f6d812cd8d48 : q11EdgeS004G013082F04AtanP2 = N3.frac (179303224009303804645084164246602379088725361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanP2_exact : (q11EdgeS004G013082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G013082F04AtanP2 = N3.frac (179303224009303804645084164246602379088725361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07d1f6d812cd8d48
  have hBridge2 : q11EdgeS004G013082F04AtanP1 = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62ddbb249da19a96
  have hBridge3 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge10 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13390415378519958543769 : Int) * (13390415378519958543769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (179303224009303804645084164246602379088725361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F04AtanP1 * (q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (179303224009303804645084164246602379088725361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179303224009303804645084164246602379088725361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (179303224009303804645084164246602379088725361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F04AtanP1 * (q11EdgeS004G013082F04AtanDown ^ 2)) = q11EdgeS004G013082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04AtanDown ^ 2) 1 q11EdgeS004G013082F04AtanP1 q11EdgeS004G013082F04AtanP2 q11EdgeS004G013082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5d0548e0e8fe9df7 : q11EdgeS004G013082F04AtanP3 = N3.frac (2400944648192390724042407229002751501127159488389945993951938825609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanP3_exact : (q11EdgeS004G013082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G013082F04AtanP3 = N3.frac (2400944648192390724042407229002751501127159488389945993951938825609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5d0548e0e8fe9df7
  have hBridge2 : q11EdgeS004G013082F04AtanP2 = N3.frac (179303224009303804645084164246602379088725361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07d1f6d812cd8d48
  have hBridge3 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge10 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179303224009303804645084164246602379088725361 : Int) * (13390415378519958543769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2400944648192390724042407229002751501127159488389945993951938825609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F04AtanP2 * (q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (2400944648192390724042407229002751501127159488389945993951938825609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2400944648192390724042407229002751501127159488389945993951938825609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2400944648192390724042407229002751501127159488389945993951938825609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F04AtanP2 * (q11EdgeS004G013082F04AtanDown ^ 2)) = q11EdgeS004G013082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04AtanDown ^ 2) 2 q11EdgeS004G013082F04AtanP2 q11EdgeS004G013082F04AtanP3 q11EdgeS004G013082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a8988dc030c217f : q11EdgeS004G013082F04AtanP4 = N3.frac (32149646140130580336746093582396564904799249919415601907682184024785819208339827684580321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanP4_exact : (q11EdgeS004G013082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G013082F04AtanP4 = N3.frac (32149646140130580336746093582396564904799249919415601907682184024785819208339827684580321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a8988dc030c217f
  have hBridge2 : q11EdgeS004G013082F04AtanP3 = N3.frac (2400944648192390724042407229002751501127159488389945993951938825609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5d0548e0e8fe9df7
  have hBridge3 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge10 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2400944648192390724042407229002751501127159488389945993951938825609 : Int) * (13390415378519958543769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32149646140130580336746093582396564904799249919415601907682184024785819208339827684580321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F04AtanP3 * (q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (32149646140130580336746093582396564904799249919415601907682184024785819208339827684580321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32149646140130580336746093582396564904799249919415601907682184024785819208339827684580321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32149646140130580336746093582396564904799249919415601907682184024785819208339827684580321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F04AtanP3 * (q11EdgeS004G013082F04AtanDown ^ 2)) = q11EdgeS004G013082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04AtanDown ^ 2) 3 q11EdgeS004G013082F04AtanP3 q11EdgeS004G013082F04AtanP4 q11EdgeS004G013082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2508d101e340ca98 : q11EdgeS004G013082F04AtanP5 = N3.frac (430497116088779349058940258250549437254601296424775246665136480269535013463274524435164549017535112763074569849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanP5_exact : (q11EdgeS004G013082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G013082F04AtanP5 = N3.frac (430497116088779349058940258250549437254601296424775246665136480269535013463274524435164549017535112763074569849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2508d101e340ca98
  have hBridge2 : q11EdgeS004G013082F04AtanP4 = N3.frac (32149646140130580336746093582396564904799249919415601907682184024785819208339827684580321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a8988dc030c217f
  have hBridge3 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge10 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32149646140130580336746093582396564904799249919415601907682184024785819208339827684580321 : Int) * (13390415378519958543769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (430497116088779349058940258250549437254601296424775246665136480269535013463274524435164549017535112763074569849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F04AtanP4 * (q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (430497116088779349058940258250549437254601296424775246665136480269535013463274524435164549017535112763074569849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (430497116088779349058940258250549437254601296424775246665136480269535013463274524435164549017535112763074569849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (430497116088779349058940258250549437254601296424775246665136480269535013463274524435164549017535112763074569849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F04AtanP4 * (q11EdgeS004G013082F04AtanDown ^ 2)) = q11EdgeS004G013082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04AtanDown ^ 2) 4 q11EdgeS004G013082F04AtanP4 q11EdgeS004G013082F04AtanP5 q11EdgeS004G013082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1abae478991675bd : q11EdgeS004G013082F04AtanP6 = N3.frac (5764535203683682862465939313718894878793583773844091810522312385179097367050653856447386172212421131760688967544898197175842114220881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanP6_exact : (q11EdgeS004G013082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G013082F04AtanP6 = N3.frac (5764535203683682862465939313718894878793583773844091810522312385179097367050653856447386172212421131760688967544898197175842114220881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1abae478991675bd
  have hBridge2 : q11EdgeS004G013082F04AtanP5 = N3.frac (430497116088779349058940258250549437254601296424775246665136480269535013463274524435164549017535112763074569849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2508d101e340ca98
  have hBridge3 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115716962363 : Int) * (115716962363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13390415378519958543769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F04AtanDown ^ 2) = (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanDown) := pow_two q11EdgeS004G013082F04AtanDown
  have hBridge10 : (q11EdgeS004G013082F04AtanDown ^ 2) = N3.frac (13390415378519958543769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (430497116088779349058940258250549437254601296424775246665136480269535013463274524435164549017535112763074569849 : Int) * (13390415378519958543769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5764535203683682862465939313718894878793583773844091810522312385179097367050653856447386172212421131760688967544898197175842114220881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F04AtanP5 * (q11EdgeS004G013082F04AtanDown ^ 2)) = N3.frac (5764535203683682862465939313718894878793583773844091810522312385179097367050653856447386172212421131760688967544898197175842114220881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5764535203683682862465939313718894878793583773844091810522312385179097367050653856447386172212421131760688967544898197175842114220881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5764535203683682862465939313718894878793583773844091810522312385179097367050653856447386172212421131760688967544898197175842114220881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F04AtanP5 * (q11EdgeS004G013082F04AtanDown ^ 2)) = q11EdgeS004G013082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F04AtanDown ^ 2) 5 q11EdgeS004G013082F04AtanP5 q11EdgeS004G013082F04AtanP6 q11EdgeS004G013082F04AtanP5_exact hBridge19
def q11EdgeS004G013082F04AtanSeries : QI := ⟨((16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Rat) / (45045 * 2 ^ 520)), ((16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G013082F04AtanShifted : QI := ⟨((16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Rat) / (45045 * 2 ^ 520)), ((16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G013082F04AtanPositive : QI := ⟨((4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G013082F04AtanValue : QI := ⟨((1611816285045 : Rat) / 1099511627776), ((1611816285047 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_925b52b3fa8a8ec3 : q11EdgeS004G013082F04AtanSeries.lo = N3.frac (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df1c9cf976115cb3 : q11EdgeS004G013082F04AtanSeries.hi = N3.frac (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanSeries_exact : atser q11EdgeS004G013082F04AtanRatio = q11EdgeS004G013082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082F04AtanRatio q11EdgeS004G013082F04AtanDown q11EdgeS004G013082F04AtanUp q11EdgeS004G013082F04AtanH0 q11EdgeS004G013082F04AtanP6 q11EdgeS004G013082F04AtanSeries
    q11EdgeS004G013082F04AtanDown_exact q11EdgeS004G013082F04AtanUp_exact q11EdgeS004G013082F04AtanH0_exact q11EdgeS004G013082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F04AtanDown = N3.frac (115716962363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082F04AtanUp = N3.frac (28929240591) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G013082F04AtanH0 = N3.frac (8914678623334208562929925832349283216929547435819309597673062144959346994850697749786339905977985015836612565689144000637213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9aa7e94ad527d754
  have hBridge7 : q11EdgeS004G013082F04AtanP6 = N3.frac (5764535203683682862465939313718894878793583773844091810522312385179097367050653856447386172212421131760688967544898197175842114220881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1abae478991675bd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (115716962363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115716962363 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G013082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (115716962363 : Int) * (8914678623334208562929925832349283216929547435819309597673062144959346994850697749786339905977985015836612565689144000637213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1031579530734605265846954544548343453883464005053326206782578404607220806368195346316314686191579450784143255221263541479423624738214319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanH0) = N3.frac (1031579530734605265846954544548343453883464005053326206782578404607220806368195346316314686191579450784143255221263541479423624738214319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115716962363 : Int) * (5764535203683682862465939313718894878793583773844091810522312385179097367050653856447386172212421131760688967544898197175842114220881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (667054503204853268753199204935051408251310580403804275868126949647498369037312908621062990579631372545057509180342313195263474824128033745701803 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanP6) = N3.frac (667054503204853268753199204935051408251310580403804275868126949647498369037312908621062990579631372545057509180342313195263474824128033745701803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (667054503204853268753199204935051408251310580403804275868126949647498369037312908621062990579631372545057509180342313195263474824128033745701803 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (667054503204853268753199204935051408251310580403804275868126949647498369037312908621062990579631372545057509180342313195263474824128033745701803 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanP6) / (13 : Rat)) = N3.frac (667054503204853268753199204935051408251310580403804275868126949647498369037312908621062990579631372545057509180342313195263474824128033745701803) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1031579530734605265846954544548343453883464005053326206782578404607220806368195346316314686191579450784143255221263541479423624738214319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (667054503204853268753199204935051408251310580403804275868126949647498369037312908621062990579631372545057509180342313195263474824128033745701803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanH0) - ((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanP6) / (13 : Rat))) = N3.frac (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1031579530734605265846954544548343453883464005053326206782578404607220806368195346316314686191579450784143255221263541479423624738214319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (667054503204853268753199204935051408251310580403804275868126949647498369037312908621062990579631372545057509180342313195263474824128033745701803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16212340685985405181427785893061506045775156503924783880340862832773625933956455330988311909638646320336139728666998923927768776269219349247300176322913488891267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanH0) + ((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanP6) / (13 : Rat))) = N3.frac (16212340685985405181427785893061506045775156503924783880340862832773625933956455330988311909638646320336139728666998923927768776269219349247300176322913488891267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28929240591 : Int) * 1099511627776 - (115716962363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G013082F04AtanUp - q11EdgeS004G013082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16212340685985405181427785893061506045775156503924783880340862832773625933956455330988311909638646320336139728666998923927768776269219349247300176322913488891267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanH0) + ((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F04AtanUp - q11EdgeS004G013082F04AtanDown)) = N3.frac (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G013082F04AtanSeries.lo = N3.frac (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_925b52b3fa8a8ec3
  have hBridge52 : q11EdgeS004G013082F04AtanSeries.hi = N3.frac (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df1c9cf976115cb3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanH0) - ((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanP6) / (13 : Rat))) = q11EdgeS004G013082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanH0) + ((q11EdgeS004G013082F04AtanDown * q11EdgeS004G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F04AtanUp - q11EdgeS004G013082F04AtanDown)) = q11EdgeS004G013082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6e19bd396e438883 : q11EdgeS004G013082F04AtanShifted.lo = N3.frac (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7a48181e0d88d1d : q11EdgeS004G013082F04AtanShifted.hi = N3.frac (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanShifted_exact : atanS q11EdgeS004G013082F04AtanReduced = q11EdgeS004G013082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082F04AtanReduced q11EdgeS004G013082F04AtanRatio q11EdgeS004G013082F04AtanIndex q11EdgeS004G013082F04AtanSeries q11EdgeS004G013082F04AtanShifted
    q11EdgeS004G013082F04AtanIndex_exact q11EdgeS004G013082F04AtanRatio_exact q11EdgeS004G013082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F04AtanSeries.lo = N3.frac (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_925b52b3fa8a8ec3
  have hBridge5 : q11EdgeS004G013082F04AtanSeries.hi = N3.frac (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df1c9cf976115cb3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G013082F04AtanSeries.lo) = N3.frac (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G013082F04AtanSeries.hi) = N3.frac (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G013082F04AtanShifted.lo = N3.frac (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e19bd396e438883
  have hBridge17 : q11EdgeS004G013082F04AtanShifted.hi = N3.frac (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7a48181e0d88d1d
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G013082F04AtanSeries.lo) = q11EdgeS004G013082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G013082F04AtanSeries.hi) = q11EdgeS004G013082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G013082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_10fe53b468481771 : q11EdgeS004G013082F04AtanPositive.lo = N3.frac (4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c30522a8a9bdb9d : q11EdgeS004G013082F04AtanPositive.hi = N3.frac (4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F04AtanPositive_exact : atanP q11EdgeS004G013082F04AtanMagnitude = q11EdgeS004G013082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082F04AtanMagnitude q11EdgeS004G013082F04AtanReduced q11EdgeS004G013082F04AtanShifted q11EdgeS004G013082F04AtanPositive
    q11EdgeS004G013082F04AtanReduced_exact q11EdgeS004G013082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F04AtanMagnitude = N3.frac (37054993952555203039549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (37054993952555203039549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33155179496505203039548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082F04AtanShifted.lo = N3.frac (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e19bd396e438883
  have hBridge24 : q11EdgeS004G013082F04AtanShifted.hi = N3.frac (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7a48181e0d88d1d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16212340686126024344876769763124090092991189680167229483677206458264076659202780200963448251996965508748634724507893328040132537597544803311773717134535329869187 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F04AtanShifted.hi) = N3.frac (4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16212340685980782493720576259909046375284956597665602298018664469141859814195398167290883331181902353811422883255261675389149004038776173366768969049055775396477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F04AtanShifted.lo) = N3.frac (4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082F04AtanPositive.lo = N3.frac (4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10fe53b468481771
  have hBridge46 : q11EdgeS004G013082F04AtanPositive.hi = N3.frac (4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c30522a8a9bdb9d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F04AtanShifted.hi) = q11EdgeS004G013082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F04AtanShifted.lo) = q11EdgeS004G013082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082F04AtanValue_exact : atanI q11EdgeS004G013082F04AtanArgument = q11EdgeS004G013082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082F04AtanArgument q11EdgeS004G013082F04AtanMagnitude q11EdgeS004G013082F04AtanPositive q11EdgeS004G013082F04AtanValue
    q11EdgeS004G013082F04AtanMagnitude_exact q11EdgeS004G013082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F04AtanArgument = N3.frac (37054993952555203039549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (37054993952555203039549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37054993952555203039549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F04AtanPositive.lo = N3.frac (4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10fe53b468481771
  have hBridge10 : q11EdgeS004G013082F04AtanPositive.hi = N3.frac (4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c30522a8a9bdb9d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1611816285045 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 400243958069332423460975818482754577101093200202445353055492326169271704768146472477865385460390301757104661165342138857310623916807306885083129475790157760112748749737951232 rfl
  have hInt13 : (4323048737268369978781825747608218964209388346535637068556979865102130611256809177396655419352657418937231095704409689621026469434766685741886496180113718163162258757220218057 : Int) * 1099511627776 < ((1611816285045 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2548753640584301787233906779389229499130879619077751715790004867348535232412824834016472640716016753420129152565176729114893202505380843716660541029478680639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G013082F04AtanPositive.lo) = N3.frac (1611816285045) 1099511627776 := root129_rdn_cert (1611816285045 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1611816285047 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 497188761987119139326309332457448281510849164126915315439134921102560015856061759862814303794515136090241696463432458142450193424878438410514903545359623865878453218101428223 rfl
  have hInt17 : (4323048737271140247258869958608976219844356768209186350236863750902675442063976536748196879438629855786956124482230652597927796843086955671213700845471262967240427488164530999 : Int) * 1099511627776 ≤ (1611816285047 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2451808836666515071368573265414535794721123655153281753406362272415246921324909546631523722381891919086992117267086409829753632997309712191228766959909214534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G013082F04AtanPositive.hi) = N3.frac (1611816285047) 1099511627776 := root129_rup_cert (1611816285047 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082F04AtanValue.lo = N3.frac (1611816285045) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082F04AtanValue.hi = N3.frac (1611816285047) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1611816285045 : Int) * 1099511627776 = (1611816285045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082F04AtanPositive.lo) = q11EdgeS004G013082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1611816285047 : Int) * 1099511627776 = (1611816285047 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082F04AtanPositive.hi) = q11EdgeS004G013082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082F04 : EV := ⟨⟨((7688440152443 : Rat) / 1099511627776), ((3844220077665 : Rat) / 549755813888)⟩, ⟨((4175323993531 : Rat) / 2199023255552), ((130478874825 : Rat) / 68719476736)⟩, ⟨((1611816285045 : Rat) / 1099511627776), ((1611816285047 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082F04AtU_exact : edge q11EdgeS004G013082F04U q11EdgeS004G013082Y = q11EdgeS004G013082F04 := by
  refine q11Edge082_exact q11EdgeS004G013082F04U q11EdgeS004G013082Y q11EdgeS004G013082F04LogArgument q11EdgeS004G013082F04AtanArgument q11EdgeS004G013082F04LogValue q11EdgeS004G013082F04AtanValue q11EdgeS004G013082F04
    q11EdgeS004G013082F04LogArgument_exact q11EdgeS004G013082F04AtanArgument_exact q11EdgeS004G013082F04LogValue_exact q11EdgeS004G013082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F04U = N3.frac (37054993952555203039549) (5580025277611661005000) := rfl
  have hBridge5 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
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
  have hInt17 : 0 < (5580025277611661005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5580025277611661004999 rfl
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (37054993952555203039549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37054993952555203039549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082F04LogValue.lo = N3.frac (4175323993531) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G013082F04LogValue.hi = N3.frac (130478874825) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4175323993531 : Int) * (2199023255552 : Int) = (4175323993531 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.lo) = N3.frac (4175323993531) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (130478874825 : Int) * (68719476736 : Int) = (130478874825 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.hi) = N3.frac (130478874825) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082F04AtanValue.lo = N3.frac (1611816285045) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082F04AtanValue.hi = N3.frac (1611816285047) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4175323993531 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1976300737979 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.lo) - (1 : Rat)) = N3.frac (1976300737979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37054993952555203039549 : Int) * (1976300737979 : Int) * (12270605352036047362413308149760000 : Int) = (73231811894242229879796872623331471 : Int) * 5580025277611661005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.lo) - (1 : Rat))) = N3.frac (73231811894242229879796872623331471) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (1611816285045 : Int) * (9586410431278162001885396992 : Int) = (9821538201430153788706640625 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082F04AtanValue.lo) = N3.frac (9821538201430153788706640625) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((73231811894242229879796872623331471 : Int) * 9586410431278162001885396992 + (9821538201430153788706640625 : Int) * 12270605352036047362413308149760000) * (12270605352036047362413308149760000 : Int) = (85803380792072826729341372623331471 : Int) * 12270605352036047362413308149760000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F04AtanValue.lo)) = N3.frac (85803380792072826729341372623331471) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((130478874825 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (61759398089 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.hi) - (1 : Rat)) = N3.frac (61759398089) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (383456417251126480075415879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (37054993952555203039549 : Int) * (61759398089 : Int) * (383456417251126480075415879680000 : Int) = (2288494122701344363267729502021861 : Int) * 5580025277611661005000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS004G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.hi) - (1 : Rat))) = N3.frac (2288494122701344363267729502021861) (383456417251126480075415879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (1611816285047 : Int) * (9586410431278162001885396992 : Int) = (9821538201442340708881796875 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082F04AtanValue.hi) = N3.frac (9821538201442340708881796875) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (383456417251126480075415879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (383456417251126480075415879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2288494122701344363267729502021861 : Int) * 9586410431278162001885396992 + (9821538201442340708881796875 : Int) * 383456417251126480075415879680000) * (383456417251126480075415879680000 : Int) = (2681355650759037991623001377021861 : Int) * 383456417251126480075415879680000 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F04AtanValue.hi)) = N3.frac (2681355650759037991623001377021861) (383456417251126480075415879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12270605352036047362413308149760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7688440152443 : Int) * 12270605352036047362413308149760000 ≤ (85803380792072826729341372623331471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46250811591814148640321354858496 rfl
  have hInt80 : (85803380792072826729341372623331471 : Int) * 1099511627776 < ((7688440152443 : Int)+1) * 12270605352036047362413308149760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12224354540444233213772986794901503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F04AtanValue.lo))) = N3.frac (7688440152443) 1099511627776 := root129_rdn_cert (7688440152443 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (383456417251126480075415879680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7688440155330 : Int)-1) * 383456417251126480075415879680000 < (2681355650759037991623001377021861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292922441976606570823496432091135 rfl
  have hInt84 : (2681355650759037991623001377021861 : Int) * 1099511627776 ≤ (7688440155330 : Int) * 383456417251126480075415879680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90533975274519909251919447588864 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F04AtanValue.hi))) = N3.frac (7688440155330) 1099511627776 := root129_rup_cert (7688440155330 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082F04.g.lo = N3.frac (7688440152443) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7688440152443 : Int) * 1099511627776 = (7688440152443 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F04AtanValue.lo))) = q11EdgeS004G013082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082F04.g.hi = N3.frac (3844220077665) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7688440155330 : Int) * 549755813888 = (3844220077665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F04AtanValue.hi))) = q11EdgeS004G013082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082F04.l.lo = N3.frac (4175323993531) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4175323993531 : Int) * 2199023255552 = (4175323993531 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.lo) = q11EdgeS004G013082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082F04.l.hi = N3.frac (130478874825) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (130478874825 : Int) * 68719476736 = (130478874825 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F04LogValue.hi) = q11EdgeS004G013082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082F04.a.lo = N3.frac (1611816285045) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1611816285045 : Int) * 1099511627776 = (1611816285045 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082F04AtanValue.lo = q11EdgeS004G013082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082F04.a.hi = N3.frac (1611816285047) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1611816285047 : Int) * 1099511627776 = (1611816285047 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082F04AtanValue.hi = q11EdgeS004G013082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082F04_exact : edge (q11EdgeS004G013082X + frequencyEdge 4) q11EdgeS004G013082Y = q11EdgeS004G013082F04 := by
  rw [q11EdgeS004G013082F04U_exact]
  exact q11EdgeS004G013082F04AtU_exact

end Li2Lean.P0.Q11Data
end
