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
def q11EdgeS004G013082P00U : Rat := ((10549873883899813265799 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082P00LogArgument : Rat := ((126508391757807888016271778368341861823108401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082P00AtanArgument : Rat := ((10549873883899813265799 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082P00U_exact : q11EdgeS004G013082X - pinnedEdge 0 = q11EdgeS004G013082P00U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 32 - (8 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (10549873883899813265799 : Int) * 5580025277611661005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G013082X - pinnedEdge 0) = N3.frac (10549873883899813265799) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082P00U = N3.frac (10549873883899813265799) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10549873883899813265799 : Int) * 5580025277611661005000 = (10549873883899813265799 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X - pinnedEdge 0) = q11EdgeS004G013082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082P00LogArgument_exact : q11EdgeS004G013082P00U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082P00LogArgument := by
  have hBridge1 : q11EdgeS004G013082P00U = N3.frac (10549873883899813265799) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10549873883899813265799 : Int) * (10549873883899813265799 : Int) * (31136682098785094467084575955037610025000000 : Int) = (111299838966191330634669278368341861823108401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082P00U * q11EdgeS004G013082P00U) = N3.frac (111299838966191330634669278368341861823108401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00U ^ 2) = (q11EdgeS004G013082P00U * q11EdgeS004G013082P00U) := pow_two q11EdgeS004G013082P00U
  have hBridge8 : (q11EdgeS004G013082P00U ^ 2) = N3.frac (111299838966191330634669278368341861823108401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((111299838966191330634669278368341861823108401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (126508391757807888016271778368341861823108401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082P00U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (126508391757807888016271778368341861823108401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082P00LogArgument = N3.frac (126508391757807888016271778368341861823108401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126508391757807888016271778368341861823108401 : Int) * 31136682098785094467084575955037610025000000 = (126508391757807888016271778368341861823108401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082P00U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082P00AtanArgument_exact : q11EdgeS004G013082P00U / q11EdgeS004G013082Y = q11EdgeS004G013082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G013082P00U = N3.frac (10549873883899813265799) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10549873883899813265799 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (10549873883899813265799 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082P00U / q11EdgeS004G013082Y) = N3.frac (10549873883899813265799) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082P00AtanArgument = N3.frac (10549873883899813265799) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10549873883899813265799 : Int) * 3899814456050000000000 = (10549873883899813265799 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082P00U / q11EdgeS004G013082Y) = q11EdgeS004G013082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082P00LogK : Int := 2
def q11EdgeS004G013082P00LogDown : Rat := ((1116829398421 : Rat) / 1099511627776)
def q11EdgeS004G013082P00LogUp : Rat := ((558414699211 : Rat) / 549755813888)
def q11EdgeS004G013082P00LogY : Rat := ((17317770645 : Rat) / 2216341026197)
theorem q11EdgeS004G013082P00LogK_exact : logRed q11EdgeS004G013082P00LogArgument = q11EdgeS004G013082P00LogK := by
  have hBridge1 : q11EdgeS004G013082P00LogArgument = N3.frac (126508391757807888016271778368341861823108401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5517879325149856878614670526066562926548399 : Int) * 126508391757807888016271778368341861823108401 + (22419152982443298231700030909233953420368486 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082P00LogArgument.num = (126508391757807888016271778368341861823108401 : Int) ∧ q11EdgeS004G013082P00LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (-5517879325149856878614670526066562926548399) (22419152982443298231700030909233953420368486) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 126508391757807888016271778368341861823108401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (126508391757807888016271778368341861823108401 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 126508391757807888016271778368341861823108401 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (124546728395140377868338303820150440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126508391757807888016271778368341861823108401 : Int) * 1 * (124546728395140377868338303820150440100000000 : Int) = (126508391757807888016271778368341861823108401 : Int) * 31136682098785094467084575955037610025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082P00LogArgument / pow2z (2 : Int)) = N3.frac (126508391757807888016271778368341861823108401) (124546728395140377868338303820150440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (124546728395140377868338303820150440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124546728395140377868338303820150440099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (126508391757807888016271778368341861823108401 : Int) * 3 ≤ (4 : Int) * 124546728395140377868338303820150440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118661738307137847424537880175576174930674797 rfl
  have hBridge42 : (q11EdgeS004G013082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (124546728395140377868338303820150440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124546728395140377868338303820150440099999999 rfl
  have hInt45 : (2 : Int) * 124546728395140377868338303820150440100000000 ≤ (126508391757807888016271778368341861823108401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130431718483142908312138727464724705269325203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G013082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 126508391757807888016271778368341861823108401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G013082P00LogDown_exact : rdn (q11EdgeS004G013082P00LogArgument / pow2z q11EdgeS004G013082P00LogK) = q11EdgeS004G013082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P00LogArgument = N3.frac (126508391757807888016271778368341861823108401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (124546728395140377868338303820150440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126508391757807888016271778368341861823108401 : Int) * 1 * (124546728395140377868338303820150440100000000 : Int) = (126508391757807888016271778368341861823108401 : Int) * 31136682098785094467084575955037610025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P00LogArgument / pow2z q11EdgeS004G013082P00LogK) = N3.frac (126508391757807888016271778368341861823108401) (124546728395140377868338303820150440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (124546728395140377868338303820150440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1116829398421 : Int) * 124546728395140377868338303820150440100000000 ≤ (126508391757807888016271778368341861823108401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102945915720816410215723604566993873510546176 rfl
  have hInt18 : (126508391757807888016271778368341861823108401 : Int) * 1099511627776 < ((1116829398421 : Int)+1) * 124546728395140377868338303820150440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21600812674323967652614699253156566589453823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082P00LogArgument / pow2z q11EdgeS004G013082P00LogK)) = N3.frac (1116829398421) 1099511627776 := root129_rdn_cert (1116829398421 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P00LogDown = N3.frac (1116829398421) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1116829398421 : Int) * 1099511627776 = (1116829398421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082P00LogArgument / pow2z q11EdgeS004G013082P00LogK)) = q11EdgeS004G013082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P00LogUp_exact : rup (q11EdgeS004G013082P00LogArgument / pow2z q11EdgeS004G013082P00LogK) = q11EdgeS004G013082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P00LogArgument = N3.frac (126508391757807888016271778368341861823108401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (124546728395140377868338303820150440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126508391757807888016271778368341861823108401 : Int) * 1 * (124546728395140377868338303820150440100000000 : Int) = (126508391757807888016271778368341861823108401 : Int) * 31136682098785094467084575955037610025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P00LogArgument / pow2z q11EdgeS004G013082P00LogK) = N3.frac (126508391757807888016271778368341861823108401) (124546728395140377868338303820150440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (124546728395140377868338303820150440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1116829398422 : Int)-1) * 124546728395140377868338303820150440100000000 < (126508391757807888016271778368341861823108401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102945915720816410215723604566993873510546175 rfl
  have hInt18 : (126508391757807888016271778368341861823108401 : Int) * 1099511627776 ≤ (1116829398422 : Int) * 124546728395140377868338303820150440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21600812674323967652614699253156566589453824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082P00LogArgument / pow2z q11EdgeS004G013082P00LogK)) = N3.frac (1116829398422) 1099511627776 := root129_rup_cert (1116829398422 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P00LogUp = N3.frac (558414699211) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1116829398422 : Int) * 549755813888 = (558414699211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082P00LogArgument / pow2z q11EdgeS004G013082P00LogK)) = q11EdgeS004G013082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P00LogY_exact : logCoordinate q11EdgeS004G013082P00LogDown = q11EdgeS004G013082P00LogY := by
  have hBridge1 : q11EdgeS004G013082P00LogDown = N3.frac (1116829398421) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1116829398421 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (17317770645 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082P00LogDown - (1 : Rat)) = N3.frac (17317770645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1116829398421 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2216341026197 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082P00LogDown + (1 : Rat)) = N3.frac (2216341026197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17317770645 : Int) * 1099511627776 * (2216341026197 : Int) = (17317770645 : Int) * 1099511627776 * (2216341026197 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082P00LogDown - (1 : Rat)) / (q11EdgeS004G013082P00LogDown + (1 : Rat))) = N3.frac (17317770645) (2216341026197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082P00LogDown = ((q11EdgeS004G013082P00LogDown - (1 : Rat)) / (q11EdgeS004G013082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082P00LogDown = N3.frac (17317770645) (2216341026197) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt23 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17317770645 : Int) * 2216341026197 = (17317770645 : Int) * 2216341026197 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082P00LogDown = q11EdgeS004G013082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082P00LogH0 : Rat := ((31460627483240250840426304983290436101666277751558205007878937005086332005823977112749062256336847983812559108238448592404964 : Rat) / 31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539)
def q11EdgeS004G013082P00LogH1 : Rat := ((6404736691872974572540228709749622251240161858217937143039117186729126169998952452980420314138555531 : Rat) / 19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913)
def q11EdgeS004G013082P00LogH2 : Rat := ((1303860530961010805715002539104022256192993435205968698850242220101284016544 : Rat) / 6519018349091807493704036451477834410981847683981173592037165312572862062095)
def q11EdgeS004G013082P00LogH3 : Rat := ((265435894368621108525905178491335705036086326083591 : Rat) / 1857963028790771887734707996753281250667267971647037)
def q11EdgeS004G013082P00LogH4 : Rat := ((54036542135064696856555124 : Rat) / 486304586895993132987998091)
def q11EdgeS004G013082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P00LogP1 : Rat := ((299905180112823716025 : Rat) / 4912167544403971040282809)
def q11EdgeS004G013082P00LogP2 : Rat := ((89943117058505233738222209897689841800625 : Rat) / 24129389984295738801749454503289366891782700930481)
def q11EdgeS004G013082P00LogP3 : Rat := ((26974406721339799352615732541621885387232867752340889667515625 : Rat) / 118527606347123772612800662754142443836033594254203156218857551137688401129)
def q11EdgeS004G013082P00LogP4 : Rat := ((8089764306199975169881397568416965278220741995036248168932902233281139542250390625 : Rat) / 582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361)
def q11EdgeS004G013082P00LogP5 : Rat := ((2426162221321195940110698261836402219007742907097167225741254075187694133870520597164194061320322265625 : Rat) / 2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049)
def q11EdgeS004G013082P00LogP6 : Rat := ((727618617968261743723093993202165665801807896911708657352570189003867262909732977920601059488568737802668913358359619140625 : Rat) / 14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641)
theorem q11EdgeS004G013082P00LogH6_exact : hsum (q11EdgeS004G013082P00LogY ^ 2) 6 0 = q11EdgeS004G013082P00LogH6 := by
  have hBridge1 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt2 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge6 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge8 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082P00LogH5_exact : hsum (q11EdgeS004G013082P00LogY ^ 2) 5 1 = q11EdgeS004G013082P00LogH5 := by
  have hBridge1 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt2 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge6 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge8 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299905180112823716025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4912167544403971040282809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH6)) = q11EdgeS004G013082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 5 0 q11EdgeS004G013082P00LogH6 q11EdgeS004G013082P00LogH5 q11EdgeS004G013082P00LogH6_exact hBridge32
theorem q11EdgeS004G013082P00LogH4_exact : hsum (q11EdgeS004G013082P00LogY ^ 2) 4 2 = q11EdgeS004G013082P00LogH4 := by
  have hBridge1 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt2 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge6 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge8 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P00LogH4 = N3.frac (54036542135064696856555124) (486304586895993132987998091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54033842988443681443110899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299905180112823716025 : Int) * (1 : Int) * (54033842988443681443110899 : Int) = (299905180112823716025 : Int) * 4912167544403971040282809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH5) = N3.frac (299905180112823716025) (54033842988443681443110899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54033842988443681443110899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (486304586895993132987998091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54033842988443681443110899 + (299905180112823716025 : Int) * 9) * (486304586895993132987998091 : Int) = (54036542135064696856555124 : Int) * 9 * 54033842988443681443110899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH5)) = N3.frac (54036542135064696856555124) (486304586895993132987998091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486304586895993132987998091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (486304586895993132987998091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54036542135064696856555124 : Int) * 486304586895993132987998091 = (54036542135064696856555124 : Int) * 486304586895993132987998091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH5)) = q11EdgeS004G013082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 4 1 q11EdgeS004G013082P00LogH5 q11EdgeS004G013082P00LogH4 q11EdgeS004G013082P00LogH5_exact hBridge32
theorem q11EdgeS004G013082P00LogH3_exact : hsum (q11EdgeS004G013082P00LogY ^ 2) 3 3 = q11EdgeS004G013082P00LogH3 := by
  have hBridge1 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt2 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge6 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge8 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P00LogH3 = N3.frac (265435894368621108525905178491335705036086326083591) (1857963028790771887734707996753281250667267971647037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P00LogH4 = N3.frac (54036542135064696856555124) (486304586895993132987998091) := rfl
  have hInt19 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (486304586895993132987998091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (265423289827253126819243999536183035809609710235291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299905180112823716025 : Int) * (54036542135064696856555124 : Int) * (265423289827253126819243999536183035809609710235291 : Int) = (1800648766854529523025565021809889496659406900 : Int) * 4912167544403971040282809 * 486304586895993132987998091 := rfl
  have hBridge23 : ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH4) = N3.frac (1800648766854529523025565021809889496659406900) (265423289827253126819243999536183035809609710235291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265423289827253126819243999536183035809609710235291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1857963028790771887734707996753281250667267971647037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 265423289827253126819243999536183035809609710235291 + (1800648766854529523025565021809889496659406900 : Int) * 7) * (1857963028790771887734707996753281250667267971647037 : Int) = (265435894368621108525905178491335705036086326083591 : Int) * 7 * 265423289827253126819243999536183035809609710235291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH4)) = N3.frac (265435894368621108525905178491335705036086326083591) (1857963028790771887734707996753281250667267971647037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1857963028790771887734707996753281250667267971647037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1857963028790771887734707996753281250667267971647037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265435894368621108525905178491335705036086326083591 : Int) * 1857963028790771887734707996753281250667267971647037 = (265435894368621108525905178491335705036086326083591 : Int) * 1857963028790771887734707996753281250667267971647037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH4)) = q11EdgeS004G013082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 3 2 q11EdgeS004G013082P00LogH4 q11EdgeS004G013082P00LogH3 q11EdgeS004G013082P00LogH4_exact hBridge32
theorem q11EdgeS004G013082P00LogH2_exact : hsum (q11EdgeS004G013082P00LogY ^ 2) 2 4 = q11EdgeS004G013082P00LogH2 := by
  have hBridge1 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt2 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge6 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge8 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P00LogH2 = N3.frac (1303860530961010805715002539104022256192993435205968698850242220101284016544) (6519018349091807493704036451477834410981847683981173592037165312572862062095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P00LogH3 = N3.frac (265435894368621108525905178491335705036086326083591) (1857963028790771887734707996753281250667267971647037) := rfl
  have hInt19 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1857963028790771887734707996753281250667267971647037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1303803669818361498740807290295566882196369536796234718407433062514572412419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299905180112823716025 : Int) * (265435894368621108525905178491335705036086326083591 : Int) * (1303803669818361498740807290295566882196369536796234718407433062514572412419 : Int) = (11372228529861394839049761691074799324779681946796088561831517342320825 : Int) * 4912167544403971040282809 * 1857963028790771887734707996753281250667267971647037 := rfl
  have hBridge23 : ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH3) = N3.frac (11372228529861394839049761691074799324779681946796088561831517342320825) (1303803669818361498740807290295566882196369536796234718407433062514572412419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1303803669818361498740807290295566882196369536796234718407433062514572412419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6519018349091807493704036451477834410981847683981173592037165312572862062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1303803669818361498740807290295566882196369536796234718407433062514572412419 + (11372228529861394839049761691074799324779681946796088561831517342320825 : Int) * 5) * (6519018349091807493704036451477834410981847683981173592037165312572862062095 : Int) = (1303860530961010805715002539104022256192993435205968698850242220101284016544 : Int) * 5 * 1303803669818361498740807290295566882196369536796234718407433062514572412419 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH3)) = N3.frac (1303860530961010805715002539104022256192993435205968698850242220101284016544) (6519018349091807493704036451477834410981847683981173592037165312572862062095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6519018349091807493704036451477834410981847683981173592037165312572862062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6519018349091807493704036451477834410981847683981173592037165312572862062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1303860530961010805715002539104022256192993435205968698850242220101284016544 : Int) * 6519018349091807493704036451477834410981847683981173592037165312572862062095 = (1303860530961010805715002539104022256192993435205968698850242220101284016544 : Int) * 6519018349091807493704036451477834410981847683981173592037165312572862062095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH3)) = q11EdgeS004G013082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 2 3 q11EdgeS004G013082P00LogH3 q11EdgeS004G013082P00LogH2 q11EdgeS004G013082P00LogH3_exact hBridge32
theorem q11EdgeS004G013082P00LogH1_exact : hsum (q11EdgeS004G013082P00LogY ^ 2) 1 5 = q11EdgeS004G013082P00LogH1 := by
  have hBridge1 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt2 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge6 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge8 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P00LogH1 = N3.frac (6404736691872974572540228709749622251240161858217937143039117186729126169998952452980420314138555531) (19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P00LogH2 = N3.frac (1303860530961010805715002539104022256192993435205968698850242220101284016544) (6519018349091807493704036451477834410981847683981173592037165312572862062095) := rfl
  have hInt19 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6519018349091807493704036451477834410981847683981173592037165312572862062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6404502071156546654194857957548413414403948903032401785557938337647569853794878898512896055143804971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299905180112823716025 : Int) * (1303860530961010805715002539104022256192993435205968698850242220101284016544 : Int) * (6404502071156546654194857957548413414403948903032401785557938337647569853794878898512896055143804971 : Int) = (78206905475972781790250733736278945404318395178452493726283027185438734691184822508086331583520 : Int) * 4912167544403971040282809 * 6519018349091807493704036451477834410981847683981173592037165312572862062095 := rfl
  have hBridge23 : ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH2) = N3.frac (78206905475972781790250733736278945404318395178452493726283027185438734691184822508086331583520) (6404502071156546654194857957548413414403948903032401785557938337647569853794878898512896055143804971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6404502071156546654194857957548413414403948903032401785557938337647569853794878898512896055143804971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6404502071156546654194857957548413414403948903032401785557938337647569853794878898512896055143804971 + (78206905475972781790250733736278945404318395178452493726283027185438734691184822508086331583520 : Int) * 3) * (19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913 : Int) = (6404736691872974572540228709749622251240161858217937143039117186729126169998952452980420314138555531 : Int) * 3 * 6404502071156546654194857957548413414403948903032401785557938337647569853794878898512896055143804971 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH2)) = N3.frac (6404736691872974572540228709749622251240161858217937143039117186729126169998952452980420314138555531) (19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6404736691872974572540228709749622251240161858217937143039117186729126169998952452980420314138555531 : Int) * 19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913 = (6404736691872974572540228709749622251240161858217937143039117186729126169998952452980420314138555531 : Int) * 19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH2)) = q11EdgeS004G013082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 1 4 q11EdgeS004G013082P00LogH2 q11EdgeS004G013082P00LogH1 q11EdgeS004G013082P00LogH2_exact hBridge32
theorem q11EdgeS004G013082P00LogH0_exact : hsum (q11EdgeS004G013082P00LogY ^ 2) 0 6 = q11EdgeS004G013082P00LogH0 := by
  have hBridge1 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt2 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge6 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge8 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P00LogH0 = N3.frac (31460627483240250840426304983290436101666277751558205007878937005086332005823977112749062256336847983812559108238448592404964) (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P00LogH1 = N3.frac (6404736691872974572540228709749622251240161858217937143039117186729126169998952452980420314138555531) (19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913) := rfl
  have hInt19 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299905180112823716025 : Int) * (6404736691872974572540228709749622251240161858217937143039117186729126169998952452980420314138555531 : Int) * (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 : Int) = (640271237050458390017291585660984247675843165014308714559483013238212452732823421607630725629973382624020087244412361425 : Int) * 4912167544403971040282809 * 19213506213469639962584573872645240243211846709097205356673815012942709561384636695538688165431414913 := rfl
  have hBridge23 : ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH1) = N3.frac (640271237050458390017291585660984247675843165014308714559483013238212452732823421607630725629973382624020087244412361425) (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 + (640271237050458390017291585660984247675843165014308714559483013238212452732823421607630725629973382624020087244412361425 : Int) * 1) * (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 : Int) = (31460627483240250840426304983290436101666277751558205007878937005086332005823977112749062256336847983812559108238448592404964 : Int) * 1 * 31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH1)) = N3.frac (31460627483240250840426304983290436101666277751558205007878937005086332005823977112749062256336847983812559108238448592404964) (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31460627483240250840426304983290436101666277751558205007878937005086332005823977112749062256336847983812559108238448592404964 : Int) * 31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 = (31460627483240250840426304983290436101666277751558205007878937005086332005823977112749062256336847983812559108238448592404964 : Int) * 31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P00LogY ^ 2) * q11EdgeS004G013082P00LogH1)) = q11EdgeS004G013082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 0 5 q11EdgeS004G013082P00LogH1 q11EdgeS004G013082P00LogH0 q11EdgeS004G013082P00LogH1_exact hBridge32
theorem q11EdgeS004G013082P00LogP0_exact : (q11EdgeS004G013082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P00LogP0 := by
  have hBridge1 : q11EdgeS004G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082P00LogP1_exact : (q11EdgeS004G013082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P00LogP1 := by
  have hBridge1 : q11EdgeS004G013082P00LogP1 = N3.frac (299905180112823716025) (4912167544403971040282809) := rfl
  have hBridge2 : q11EdgeS004G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt4 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge8 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge10 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (299905180112823716025 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 1 * 4912167544403971040282809 := rfl
  have hBridge15 : (q11EdgeS004G013082P00LogP0 * (q11EdgeS004G013082P00LogY ^ 2)) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299905180112823716025 : Int) * 4912167544403971040282809 = (299905180112823716025 : Int) * 4912167544403971040282809 := rfl
  have hBridge19 : (q11EdgeS004G013082P00LogP0 * (q11EdgeS004G013082P00LogY ^ 2)) = q11EdgeS004G013082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 0 q11EdgeS004G013082P00LogP0 q11EdgeS004G013082P00LogP1 q11EdgeS004G013082P00LogP0_exact hBridge19
theorem q11EdgeS004G013082P00LogP2_exact : (q11EdgeS004G013082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P00LogP2 := by
  have hBridge1 : q11EdgeS004G013082P00LogP2 = N3.frac (89943117058505233738222209897689841800625) (24129389984295738801749454503289366891782700930481) := rfl
  have hBridge2 : q11EdgeS004G013082P00LogP1 = N3.frac (299905180112823716025) (4912167544403971040282809) := rfl
  have hBridge3 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt4 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge8 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge10 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge9.trans hBridge8
  have hInt11 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24129389984295738801749454503289366891782700930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299905180112823716025 : Int) * (299905180112823716025 : Int) * (24129389984295738801749454503289366891782700930481 : Int) = (89943117058505233738222209897689841800625 : Int) * 4912167544403971040282809 * 4912167544403971040282809 := rfl
  have hBridge15 : (q11EdgeS004G013082P00LogP1 * (q11EdgeS004G013082P00LogY ^ 2)) = N3.frac (89943117058505233738222209897689841800625) (24129389984295738801749454503289366891782700930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24129389984295738801749454503289366891782700930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24129389984295738801749454503289366891782700930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89943117058505233738222209897689841800625 : Int) * 24129389984295738801749454503289366891782700930481 = (89943117058505233738222209897689841800625 : Int) * 24129389984295738801749454503289366891782700930481 := rfl
  have hBridge19 : (q11EdgeS004G013082P00LogP1 * (q11EdgeS004G013082P00LogY ^ 2)) = q11EdgeS004G013082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 1 q11EdgeS004G013082P00LogP1 q11EdgeS004G013082P00LogP2 q11EdgeS004G013082P00LogP1_exact hBridge19
theorem q11EdgeS004G013082P00LogP3_exact : (q11EdgeS004G013082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P00LogP3 := by
  have hBridge1 : q11EdgeS004G013082P00LogP3 = N3.frac (26974406721339799352615732541621885387232867752340889667515625) (118527606347123772612800662754142443836033594254203156218857551137688401129) := rfl
  have hBridge2 : q11EdgeS004G013082P00LogP2 = N3.frac (89943117058505233738222209897689841800625) (24129389984295738801749454503289366891782700930481) := rfl
  have hBridge3 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt4 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge8 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge10 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge9.trans hBridge8
  have hInt11 : (24129389984295738801749454503289366891782700930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (118527606347123772612800662754142443836033594254203156218857551137688401129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89943117058505233738222209897689841800625 : Int) * (299905180112823716025 : Int) * (118527606347123772612800662754142443836033594254203156218857551137688401129 : Int) = (26974406721339799352615732541621885387232867752340889667515625 : Int) * 24129389984295738801749454503289366891782700930481 * 4912167544403971040282809 := rfl
  have hBridge15 : (q11EdgeS004G013082P00LogP2 * (q11EdgeS004G013082P00LogY ^ 2)) = N3.frac (26974406721339799352615732541621885387232867752340889667515625) (118527606347123772612800662754142443836033594254203156218857551137688401129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118527606347123772612800662754142443836033594254203156218857551137688401129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118527606347123772612800662754142443836033594254203156218857551137688401129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26974406721339799352615732541621885387232867752340889667515625 : Int) * 118527606347123772612800662754142443836033594254203156218857551137688401129 = (26974406721339799352615732541621885387232867752340889667515625 : Int) * 118527606347123772612800662754142443836033594254203156218857551137688401129 := rfl
  have hBridge19 : (q11EdgeS004G013082P00LogP2 * (q11EdgeS004G013082P00LogY ^ 2)) = q11EdgeS004G013082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 2 q11EdgeS004G013082P00LogP2 q11EdgeS004G013082P00LogP3 q11EdgeS004G013082P00LogP2_exact hBridge19
theorem q11EdgeS004G013082P00LogP4_exact : (q11EdgeS004G013082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P00LogP4 := by
  have hBridge1 : q11EdgeS004G013082P00LogP4 = N3.frac (8089764306199975169881397568416965278220741995036248168932902233281139542250390625) (582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361) := rfl
  have hBridge2 : q11EdgeS004G013082P00LogP3 = N3.frac (26974406721339799352615732541621885387232867752340889667515625) (118527606347123772612800662754142443836033594254203156218857551137688401129) := rfl
  have hBridge3 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt4 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge8 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge10 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge9.trans hBridge8
  have hInt11 : (118527606347123772612800662754142443836033594254203156218857551137688401129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26974406721339799352615732541621885387232867752340889667515625 : Int) * (299905180112823716025 : Int) * (582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361 : Int) = (8089764306199975169881397568416965278220741995036248168932902233281139542250390625 : Int) * 118527606347123772612800662754142443836033594254203156218857551137688401129 * 4912167544403971040282809 := rfl
  have hBridge15 : (q11EdgeS004G013082P00LogP3 * (q11EdgeS004G013082P00LogY ^ 2)) = N3.frac (8089764306199975169881397568416965278220741995036248168932902233281139542250390625) (582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8089764306199975169881397568416965278220741995036248168932902233281139542250390625 : Int) * 582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361 = (8089764306199975169881397568416965278220741995036248168932902233281139542250390625 : Int) * 582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361 := rfl
  have hBridge19 : (q11EdgeS004G013082P00LogP3 * (q11EdgeS004G013082P00LogY ^ 2)) = q11EdgeS004G013082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 3 q11EdgeS004G013082P00LogP3 q11EdgeS004G013082P00LogP4 q11EdgeS004G013082P00LogP3_exact hBridge19
theorem q11EdgeS004G013082P00LogP5_exact : (q11EdgeS004G013082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P00LogP5 := by
  have hBridge1 : q11EdgeS004G013082P00LogP5 = N3.frac (2426162221321195940110698261836402219007742907097167225741254075187694133870520597164194061320322265625) (2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049) := rfl
  have hBridge2 : q11EdgeS004G013082P00LogP4 = N3.frac (8089764306199975169881397568416965278220741995036248168932902233281139542250390625) (582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361) := rfl
  have hBridge3 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt4 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge8 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge10 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge9.trans hBridge8
  have hInt11 : (582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8089764306199975169881397568416965278220741995036248168932902233281139542250390625 : Int) * (299905180112823716025 : Int) * (2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049 : Int) = (2426162221321195940110698261836402219007742907097167225741254075187694133870520597164194061320322265625 : Int) * 582227461014231514017714359777128492218540809366581980505267121604324532163170808955717823194891361 * 4912167544403971040282809 := rfl
  have hBridge15 : (q11EdgeS004G013082P00LogP4 * (q11EdgeS004G013082P00LogY ^ 2)) = N3.frac (2426162221321195940110698261836402219007742907097167225741254075187694133870520597164194061320322265625) (2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2426162221321195940110698261836402219007742907097167225741254075187694133870520597164194061320322265625 : Int) * 2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049 = (2426162221321195940110698261836402219007742907097167225741254075187694133870520597164194061320322265625 : Int) * 2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049 := rfl
  have hBridge19 : (q11EdgeS004G013082P00LogP4 * (q11EdgeS004G013082P00LogY ^ 2)) = q11EdgeS004G013082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 4 q11EdgeS004G013082P00LogP4 q11EdgeS004G013082P00LogP5 q11EdgeS004G013082P00LogP4_exact hBridge19
theorem q11EdgeS004G013082P00LogP6_exact : (q11EdgeS004G013082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P00LogP6 := by
  have hBridge1 : q11EdgeS004G013082P00LogP6 = N3.frac (727618617968261743723093993202165665801807896911708657352570189003867262909732977920601059488568737802668913358359619140625) (14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641) := rfl
  have hBridge2 : q11EdgeS004G013082P00LogP5 = N3.frac (2426162221321195940110698261836402219007742907097167225741254075187694133870520597164194061320322265625) (2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049) := rfl
  have hBridge3 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hInt4 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge8 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge10 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge9.trans hBridge8
  have hInt11 : (2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2426162221321195940110698261836402219007742907097167225741254075187694133870520597164194061320322265625 : Int) * (299905180112823716025 : Int) * (14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641 : Int) = (727618617968261743723093993202165665801807896911708657352570189003867262909732977920601059488568737802668913358359619140625 : Int) * 2859998837454836398366935244700434101583509264399380972651307047461190344851931299029768602328292546402721371650109470913049 * 4912167544403971040282809 := rfl
  have hBridge15 : (q11EdgeS004G013082P00LogP5 * (q11EdgeS004G013082P00LogY ^ 2)) = N3.frac (727618617968261743723093993202165665801807896911708657352570189003867262909732977920601059488568737802668913358359619140625) (14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (727618617968261743723093993202165665801807896911708657352570189003867262909732977920601059488568737802668913358359619140625 : Int) * 14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641 = (727618617968261743723093993202165665801807896911708657352570189003867262909732977920601059488568737802668913358359619140625 : Int) * 14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641 := rfl
  have hBridge19 : (q11EdgeS004G013082P00LogP5 * (q11EdgeS004G013082P00LogY ^ 2)) = q11EdgeS004G013082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00LogY ^ 2) 5 q11EdgeS004G013082P00LogP5 q11EdgeS004G013082P00LogP6 q11EdgeS004G013082P00LogP5_exact hBridge19
def q11EdgeS004G013082P00LogPositive : QI := ⟨((24084837101 : Rat) / 17179869184), ((770714787233 : Rat) / 549755813888)⟩
theorem q11EdgeS004G013082P00LogPositive_exact : logPos q11EdgeS004G013082P00LogArgument q11EdgeS004G013082P00LogK = q11EdgeS004G013082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082P00LogArgument q11EdgeS004G013082P00LogK q11EdgeS004G013082P00LogDown q11EdgeS004G013082P00LogUp q11EdgeS004G013082P00LogY q11EdgeS004G013082P00LogH0 q11EdgeS004G013082P00LogP6 q11EdgeS004G013082P00LogPositive
    q11EdgeS004G013082P00LogDown_exact q11EdgeS004G013082P00LogUp_exact q11EdgeS004G013082P00LogY_exact q11EdgeS004G013082P00LogH0_exact q11EdgeS004G013082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P00LogDown = N3.frac (1116829398421) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P00LogUp = N3.frac (558414699211) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082P00LogY = N3.frac (17317770645) (2216341026197) := rfl
  have hBridge7 : q11EdgeS004G013082P00LogH0 = N3.frac (31460627483240250840426304983290436101666277751558205007878937005086332005823977112749062256336847983812559108238448592404964) (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539) := rfl
  have hBridge8 : q11EdgeS004G013082P00LogP6 = N3.frac (727618617968261743723093993202165665801807896911708657352570189003867262909732977920601059488568737802668913358359619140625) (14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1116829398421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116829398420 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2216341026197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2216341026196 rfl
  have hInt15 : (0 : Int) * 2216341026197 ≤ (17317770645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17317770645 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G013082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17317770645 : Int) * (31460627483240250840426304983290436101666277751558205007878937005086332005823977112749062256336847983812559108238448592404964 : Int) * (69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 : Int) = (544827931102538245486771243725444329830684500432351285694337848980488296101182439880317565594067731245896571306979182693892255511481780 : Int) * 2216341026197 * 31459987212003200382036287691704775117418601908393190699164377522073093793371244289327454625611218010429935088151204180043539 := rfl
  have hBridge21 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0) = N3.frac (544827931102538245486771243725444329830684500432351285694337848980488296101182439880317565594067731245896571306979182693892255511481780) (69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (544827931102538245486771243725444329830684500432351285694337848980488296101182439880317565594067731245896571306979182693892255511481780 : Int) * (69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 : Int) = (1089655862205076490973542487450888659661369000864702571388675697960976592202364879760635131188135462491793142613958365387784511022963560 : Int) * 1 * 69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) = N3.frac (1089655862205076490973542487450888659661369000864702571388675697960976592202364879760635131188135462491793142613958365387784511022963560) (69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31136917328103555738028867307578609877206403524721602220346920459914665700445574922188569260410600298842744257207780698682200967747823991975183683866629391170277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17317770645 : Int) * (727618617968261743723093993202165665801807896911708657352570189003867262909732977920601059488568737802668913358359619140625 : Int) * (31136917328103555738028867307578609877206403524721602220346920459914665700445574922188569260410600298842744257207780698682200967747823991975183683866629391170277 : Int) = (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125 : Int) * 2216341026197 * 14048793466378735627462168535867080355909356656292594819772685686151011410404594330845033131302117931365778465145247165157419811355245963460408474641 := rfl
  have hBridge31 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) = N3.frac (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125) (31136917328103555738028867307578609877206403524721602220346920459914665700445574922188569260410600298842744257207780698682200967747823991975183683866629391170277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2216341026197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17317770645 : Int) * (17317770645 : Int) * (4912167544403971040282809 : Int) = (299905180112823716025 : Int) * 2216341026197 * 2216341026197 := rfl
  have hBridge36 : (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) = N3.frac (299905180112823716025) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G013082P00LogY ^ 2) = (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogY) := pow_two q11EdgeS004G013082P00LogY
  have hBridge38 : (q11EdgeS004G013082P00LogY ^ 2) = N3.frac (299905180112823716025) (4912167544403971040282809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4912167544403971040282809 - (299905180112823716025 : Int) * 1) * (4912167544403971040282809 : Int) = (4911867639223858216566784 : Int) * 1 * 4912167544403971040282809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2)) = N3.frac (4911867639223858216566784) (4912167544403971040282809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (31136917328103555738028867307578609877206403524721602220346920459914665700445574922188569260410600298842744257207780698682200967747823991975183683866629391170277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4912167544403971040282809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31135016309313982659468020801831987410699550083805754428741000433435546274122805223687907453282252111949329491121870473245512544044759534681538738054671947005952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4911867639223858216566784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125 : Int) * 4912167544403971040282809 * (31135016309313982659468020801831987410699550083805754428741000433435546274122805223687907453282252111949329491121870473245512544044759534681538738054671947005952 : Int) = (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125 : Int) * 31136917328103555738028867307578609877206403524721602220346920459914665700445574922188569260410600298842744257207780698682200967747823991975183683866629391170277 * (4911867639223858216566784 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))) = N3.frac (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125) (31135016309313982659468020801831987410699550083805754428741000433435546274122805223687907453282252111949329491121870473245512544044759534681538738054671947005952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (31135016309313982659468020801831987410699550083805754428741000433435546274122805223687907453282252111949329491121870473245512544044759534681538738054671947005952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125 : Int) * (15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 : Int) = (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125 : Int) * 1 * 31135016309313982659468020801831987410699550083805754428741000433435546274122805223687907453282252111949329491121870473245512544044759534681538738054671947005952 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2)))) = N3.frac (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125) (15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G013082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G013082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G013082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((558414699211 : Int) * 1099511627776 - (1116829398421 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G013082P00LogUp - q11EdgeS004G013082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1116829398421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1116829398421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1116829398421 : Int) = (1 : Int) * 1099511627776 * (1116829398421 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G013082P00LogUp - q11EdgeS004G013082P00LogDown) / q11EdgeS004G013082P00LogDown) = N3.frac (1) (1116829398421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1089655862205076490973542487450888659661369000864702571388675697960976592202364879760635131188135462491793142613958365387784511022963560 : Int) * 15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 - (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125 : Int) * 69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183) * (1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816 : Int) = (22116716394444986840980943924390047360936152252991990393977012423060323566844291192017393715853651100760031947945033674737117329230064604075822910407197501745 : Int) * 69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 * 15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))))) = N3.frac (22116716394444986840980943924390047360936152252991990393977012423060323566844291192017393715853651100760031947945033674737117329230064604075822910407197501745) (1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G013082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22116716394444986840980943924390047360936152252991990393977012423060323566844291192017393715853651100760031947945033674737117329230064604075822910407197501745 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816) * (674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 : Int) = (946063676826641603437428418133469706491582925700007459141444465550283420578228980341427944072893064426269250442740004721963174766975589993622196574750764571500911194369472997 : Int) * 1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))))) + ((q11EdgeS004G013082P00LogK : Rat) * L2.lo)) = N3.frac (946063676826641603437428418133469706491582925700007459141444465550283420578228980341427944072893064426269250442740004721963174766975589993622196574750764571500911194369472997) (674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1089655862205076490973542487450888659661369000864702571388675697960976592202364879760635131188135462491793142613958365387784511022963560 : Int) * 15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 + (12600732343006232767124310164052294117649429185066774343092703434433274277094671049821818168767034400583761510411448577706895751953125 : Int) * 69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183) * (15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 : Int) = (243283880338894855250790408369755206982763209031532222438335371952521929368835889297598199740938716297702451071031707956177091789053731467731207428270676425445 : Int) * 69726060341595670130770528307125281648104655323265186861553092387658200716843055044398786759893121363591370982441137527898973175399591183 * 15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))))) = N3.frac (243283880338894855250790408369755206982763209031532222438335371952521929368835889297598199740938716297702451071031707956177091789053731467731207428270676425445) (15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1116829398421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((243283880338894855250790408369755206982763209031532222438335371952521929368835889297598199740938716297702451071031707956177091789053731467731207428270676425445 : Int) * 1116829398421 + (1 : Int) * 15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976) * (1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816 : Int) = (22116716395712170545189135535543317103624668657148714595215392972369085303986743368920355968379349051553935266660202691060914913672740556725358758947999798991 : Int) * 15567508154656991329734010400915993705349775041902877214370500216717773137061402611843953726641126055974664745560935236622756272022379767340769369027335973502976 * 1116829398421 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))))) + ((q11EdgeS004G013082P00LogUp - q11EdgeS004G013082P00LogDown) / q11EdgeS004G013082P00LogDown)) = N3.frac (22116716395712170545189135535543317103624668657148714595215392972369085303986743368920355968379349051553935266660202691060914913672740556725358758947999798991) (1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G013082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((22116716395712170545189135535543317103624668657148714595215392972369085303986743368920355968379349051553935266660202691060914913672740556725358758947999798991 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816) * (674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 : Int) = (946063676827245843715214028160436146078094091199588707408545481860463830336420001236751616413108638286889438893949901472478813591784894402319429206000347763996237268538574363 : Int) * 1415228014059726484521273672810544882304525003809352474033681837883433921551036601076723066058284186906787704141903203329341479274761797030979033547939633954816 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))))) + ((q11EdgeS004G013082P00LogUp - q11EdgeS004G013082P00LogDown) / q11EdgeS004G013082P00LogDown)) + ((q11EdgeS004G013082P00LogK : Rat) * L2.hi)) = N3.frac (946063676827245843715214028160436146078094091199588707408545481860463830336420001236751616413108638286889438893949901472478813591784894402319429206000347763996237268538574363) (674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1541429574464 : Int) * 674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 ≤ (946063676826641603437428418133469706491582925700007459141444465550283420578228980341427944072893064426269250442740004721963174766975589993622196574750764571500911194369472997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47172576724524393799901100307021779106558801930436350082957272246763195580374697694372967892184670954179027999559481415981360645217497479919564555959094788399580894747164672 rfl
  have hInt114 : (946063676826641603437428418133469706491582925700007459141444465550283420578228980341427944072893064426269250442740004721963174766975589993622196574750764571500911194369472997 : Int) * 1099511627776 < ((1541429574464 : Int)+1) * 674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627660727709167815692435970544564029792617320644061098854307092893881794172889062432085708473803195879883407218251723174502056519948306920991305780544713211600419105252835327 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))))) + ((q11EdgeS004G013082P00LogK : Rat) * L2.lo))) = N3.frac (1541429574464) 1099511627776 := root129_rdn_cert (1541429574464 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1541429574466 : Int)-1) * 674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 < (946063676827245843715214028160436146078094091199588707408545481860463830336420001236751616413108638286889438893949901472478813591784894402319429206000347763996237268538574363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36708483686710677806581274543491921450893207882156572976080560561402139591670818744407173762656752997786525582091288436079926677039115010781475121522005869963930508552306687 rfl
  have hInt118 : (946063676827245843715214028160436146078094091199588707408545481860463830336420001236751616413108638286889438893949901472478813591784894402319429206000347763996237268538574363 : Int) * 1099511627776 ≤ (1541429574466 : Int) * 674833304433692209492337070851585808899176122574497448937264365140644989753263760126458676365987866834062435217811204590483417165165804400910870336503808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638124820746981531685755796308093887448282914692340875961183804579242850161592941382051502603331113836275909635719916154403490488126689390129395214981802130036069491447693312 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))))) + ((q11EdgeS004G013082P00LogUp - q11EdgeS004G013082P00LogDown) / q11EdgeS004G013082P00LogDown)) + ((q11EdgeS004G013082P00LogK : Rat) * L2.hi))) = N3.frac (1541429574466) 1099511627776 := root129_rup_cert (1541429574466 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G013082P00LogPositive.lo = N3.frac (24084837101) (17179869184) := rfl
  have hBridge121 : q11EdgeS004G013082P00LogPositive.hi = N3.frac (770714787233) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1541429574464 : Int) * 17179869184 = (24084837101 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))))) + ((q11EdgeS004G013082P00LogK : Rat) * L2.lo))) = q11EdgeS004G013082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1541429574466 : Int) * 549755813888 = (770714787233 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P00LogY * q11EdgeS004G013082P00LogP6) / ((1 : Rat) - (q11EdgeS004G013082P00LogY ^ 2))))) + ((q11EdgeS004G013082P00LogUp - q11EdgeS004G013082P00LogDown) / q11EdgeS004G013082P00LogDown)) + ((q11EdgeS004G013082P00LogK : Rat) * L2.hi))) = q11EdgeS004G013082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G013082P00LogValue : QI := ⟨((24084837101 : Rat) / 17179869184), ((770714787233 : Rat) / 549755813888)⟩
theorem q11EdgeS004G013082P00LogValue_exact : logI q11EdgeS004G013082P00LogArgument = q11EdgeS004G013082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082P00LogArgument q11EdgeS004G013082P00LogK q11EdgeS004G013082P00LogPositive q11EdgeS004G013082P00LogValue q11EdgeS004G013082P00LogK_exact q11EdgeS004G013082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P00LogArgument = N3.frac (126508391757807888016271778368341861823108401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (126508391757807888016271778368341861823108401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126508391757807888016271778368341861823108400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P00LogPositive.lo = N3.frac (24084837101) (17179869184) := rfl
  have hBridge10 : q11EdgeS004G013082P00LogPositive.hi = N3.frac (770714787233) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G013082P00LogValue.lo = N3.frac (24084837101) (17179869184) := rfl
  have hBridge12 : q11EdgeS004G013082P00LogValue.hi = N3.frac (770714787233) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24084837101 : Int) * 17179869184 = (24084837101 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS004G013082P00LogPositive.lo = q11EdgeS004G013082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (770714787233 : Int) * 549755813888 = (770714787233 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G013082P00LogPositive.hi = q11EdgeS004G013082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082P00AtanMagnitude : Rat := ((10549873883899813265799 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082P00AtanReduced : Rat := ((3899814456050000000000 : Rat) / 10549873883899813265799)
def q11EdgeS004G013082P00AtanRatio : Rat := ((5049383940300186734201 : Rat) / 46099309991649253063196)
def q11EdgeS004G013082P00AtanDown : Rat := ((15054065767 : Rat) / 137438953472)
def q11EdgeS004G013082P00AtanUp : Rat := ((120432526137 : Rat) / 1099511627776)
def q11EdgeS004G013082P00AtanIndex : Nat := 1
theorem q11EdgeS004G013082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082P00AtanArgument = q11EdgeS004G013082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082P00AtanArgument = N3.frac (10549873883899813265799) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (10549873883899813265799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10549873883899813265799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082P00AtanMagnitude = N3.frac (10549873883899813265799) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10549873883899813265799 : Int) * 3899814456050000000000 = (10549873883899813265799 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082P00AtanArgument = q11EdgeS004G013082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082P00AtanMagnitude = q11EdgeS004G013082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G013082P00AtanMagnitude = N3.frac (10549873883899813265799) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (10549873883899813265799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6650059427849813265798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (10549873883899813265799 : Int) = (3899814456050000000000 : Int) * 1 * (10549873883899813265799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082P00AtanMagnitude) = N3.frac (3899814456050000000000) (10549873883899813265799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082P00AtanReduced = N3.frac (3899814456050000000000) (10549873883899813265799) := rfl
  have hInt14 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 10549873883899813265799 = (3899814456050000000000 : Int) * 10549873883899813265799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082P00AtanMagnitude) = q11EdgeS004G013082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082P00AtanIndex_exact : atIdx q11EdgeS004G013082P00AtanReduced = q11EdgeS004G013082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G013082P00AtanReduced = N3.frac (3899814456050000000000) (10549873883899813265799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10549873883899813265799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10549873883899813265798 rfl
  have hInt12 : (1 : Int) * 10549873883899813265799 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20648641764500186734201 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10549873883899813265799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10549873883899813265798 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3899814456050000000000 : Int) * 8 < (3 : Int) * 10549873883899813265799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451106003299439797396 rfl
  have hBridge25 : q11EdgeS004G013082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G013082P00AtanIndex]
theorem q11EdgeS004G013082P00AtanRatio_exact : (q11EdgeS004G013082P00AtanReduced - (q11EdgeS004G013082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082P00AtanReduced * ((q11EdgeS004G013082P00AtanIndex : Rat) / 4)) = q11EdgeS004G013082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G013082P00AtanReduced = N3.frac (3899814456050000000000) (10549873883899813265799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G013082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G013082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42199495535599253063196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 4 - (1 : Int) * 10549873883899813265799) * (42199495535599253063196 : Int) = (5049383940300186734201 : Int) * 10549873883899813265799 * 4 := rfl
  have hBridge16 : (q11EdgeS004G013082P00AtanReduced - ((q11EdgeS004G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5049383940300186734201) (42199495535599253063196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (1 : Int) * (10549873883899813265799 : Int) = (974953614012500000000 : Int) * 10549873883899813265799 * 4 := rfl
  have hBridge22 : (q11EdgeS004G013082P00AtanReduced * ((q11EdgeS004G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (974953614012500000000) (10549873883899813265799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10549873883899813265799 + (974953614012500000000 : Int) * 1) * (10549873883899813265799 : Int) = (11524827497912313265799 : Int) * 1 * 10549873883899813265799 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082P00AtanReduced * ((q11EdgeS004G013082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11524827497912313265799) (10549873883899813265799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42199495535599253063196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10549873883899813265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46099309991649253063196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11524827497912313265799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5049383940300186734201 : Int) * 10549873883899813265799 * (46099309991649253063196 : Int) = (5049383940300186734201 : Int) * 42199495535599253063196 * (11524827497912313265799 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P00AtanReduced - ((q11EdgeS004G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P00AtanReduced * ((q11EdgeS004G013082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5049383940300186734201) (46099309991649253063196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082P00AtanRatio = N3.frac (5049383940300186734201) (46099309991649253063196) := rfl
  have hInt35 : (46099309991649253063196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46099309991649253063196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5049383940300186734201 : Int) * 46099309991649253063196 = (5049383940300186734201 : Int) * 46099309991649253063196 := rfl
  have hBridge38 : ((q11EdgeS004G013082P00AtanReduced - ((q11EdgeS004G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P00AtanReduced * ((q11EdgeS004G013082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082P00AtanDown_exact : rdn q11EdgeS004G013082P00AtanRatio = q11EdgeS004G013082P00AtanDown := by
  have hBridge1 : q11EdgeS004G013082P00AtanRatio = N3.frac (5049383940300186734201) (46099309991649253063196) := rfl
  have hInt2 : 0 < (46099309991649253063196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120432526136 : Int) * 46099309991649253063196 ≤ (5049383940300186734201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44586510919872631076320 rfl
  have hInt4 : (5049383940300186734201 : Int) * 1099511627776 < ((120432526136 : Int)+1) * 46099309991649253063196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1512799071776621986875 rfl
  have hBridge5 : (rdn q11EdgeS004G013082P00AtanRatio) = N3.frac (120432526136) 1099511627776 := root129_rdn_cert (120432526136 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120432526136 : Int) * 137438953472 = (15054065767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082P00AtanRatio) = q11EdgeS004G013082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082P00AtanUp_exact : rup q11EdgeS004G013082P00AtanRatio = q11EdgeS004G013082P00AtanUp := by
  have hBridge1 : q11EdgeS004G013082P00AtanRatio = N3.frac (5049383940300186734201) (46099309991649253063196) := rfl
  have hInt2 : 0 < (46099309991649253063196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120432526137 : Int)-1) * 46099309991649253063196 < (5049383940300186734201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44586510919872631076319 rfl
  have hInt4 : (5049383940300186734201 : Int) * 1099511627776 ≤ (120432526137 : Int) * 46099309991649253063196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1512799071776621986876 rfl
  have hBridge5 : (rup q11EdgeS004G013082P00AtanRatio) = N3.frac (120432526137) 1099511627776 := root129_rup_cert (120432526137 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P00AtanUp = N3.frac (120432526137) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120432526137 : Int) * 1099511627776 = (120432526137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082P00AtanRatio) = q11EdgeS004G013082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082P00AtanH0 : Rat := ((8299917842327275557567889329374475080278989054807237663667820025829498669675699919910625364558134965122940665143477 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G013082P00AtanH1 : Rat := ((145998999820492431390176010144126920219766119367413388844710193205854438997731483751038989947 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G013082P00AtanH2 : Rat := ((4631153677884935399377024530346210794791022275756506115802227905926997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G013082P00AtanH3 : Rat := ((34997992611024424951046490913486361792752440415 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G013082P00AtanH4 : Rat := ((205744501181209937718023 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G013082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P00AtanP1 : Rat := ((226624896117161298289 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G013082P00AtanP2 : Rat := ((51358843540114150093665975704764034327521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G013082P00AtanP3 : Rat := ((11639192581975909880886836679064392653090962587021723402911569 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G013082P00AtanP4 : Rat := ((2637730809777924965201347412728718494319392943891099381433791677553198466698005441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G013082P00AtanP5 : Rat := ((597775470750957994545035961164929914155836799642119581379724304771466992220890937696881584354345990449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G013082P00AtanP6 : Rat := ((135470803960323047652637726446662473733131616110059346263017057799743700327405208034607714307460145203172064364506434041761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G013082P00AtanH6_exact : hsum (-q11EdgeS004G013082P00AtanDown ^ 2) 6 0 = q11EdgeS004G013082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge8 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (-226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082P00AtanH5_exact : hsum (-q11EdgeS004G013082P00AtanDown ^ 2) 5 1 = q11EdgeS004G013082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge8 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (-226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-226624896117161298289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH6)) = q11EdgeS004G013082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P00AtanDown ^ 2) 5 0 q11EdgeS004G013082P00AtanH6 q11EdgeS004G013082P00AtanH5 q11EdgeS004G013082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1145538c639d0de2 : q11EdgeS004G013082P00AtanH4 = N3.frac (205744501181209937718023) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanH4_exact : hsum (-q11EdgeS004G013082P00AtanDown ^ 2) 4 2 = q11EdgeS004G013082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge8 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (-226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P00AtanH4 = N3.frac (205744501181209937718023) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1145538c639d0de2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-226624896117161298289 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-226624896117161298289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH5) = N3.frac (-226624896117161298289) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-226624896117161298289 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205744501181209937718023 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH5)) = N3.frac (205744501181209937718023) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205744501181209937718023 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205744501181209937718023 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH5)) = q11EdgeS004G013082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P00AtanDown ^ 2) 4 1 q11EdgeS004G013082P00AtanH5 q11EdgeS004G013082P00AtanH4 q11EdgeS004G013082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2788a7613a1910dc : q11EdgeS004G013082P00AtanH3 = N3.frac (34997992611024424951046490913486361792752440415) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanH3_exact : hsum (-q11EdgeS004G013082P00AtanDown ^ 2) 3 3 = q11EdgeS004G013082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge8 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (-226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P00AtanH3 = N3.frac (34997992611024424951046490913486361792752440415) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2788a7613a1910dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P00AtanH4 = N3.frac (205744501181209937718023) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1145538c639d0de2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-226624896117161298289 : Int) * (205744501181209937718023 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-46626826206868872163726690055520404674362647 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH4) = N3.frac (-46626826206868872163726690055520404674362647) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-46626826206868872163726690055520404674362647 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (34997992611024424951046490913486361792752440415 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH4)) = N3.frac (34997992611024424951046490913486361792752440415) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (34997992611024424951046490913486361792752440415 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (34997992611024424951046490913486361792752440415 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH4)) = q11EdgeS004G013082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P00AtanDown ^ 2) 3 2 q11EdgeS004G013082P00AtanH4 q11EdgeS004G013082P00AtanH3 q11EdgeS004G013082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f821d8fe9a5cd347 : q11EdgeS004G013082P00AtanH2 = N3.frac (4631153677884935399377024530346210794791022275756506115802227905926997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanH2_exact : hsum (-q11EdgeS004G013082P00AtanDown ^ 2) 2 4 = q11EdgeS004G013082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge8 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (-226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P00AtanH2 = N3.frac (4631153677884935399377024530346210794791022275756506115802227905926997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f821d8fe9a5cd347
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P00AtanH3 = N3.frac (34997992611024424951046490913486361792752440415) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2788a7613a1910dc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-226624896117161298289 : Int) * (34997992611024424951046490913486361792752440415 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-7931416439782589009807166695988043883322599089729613309794513949935 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH3) = N3.frac (-7931416439782589009807166695988043883322599089729613309794513949935) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-7931416439782589009807166695988043883322599089729613309794513949935 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4631153677884935399377024530346210794791022275756506115802227905926997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH3)) = N3.frac (4631153677884935399377024530346210794791022275756506115802227905926997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4631153677884935399377024530346210794791022275756506115802227905926997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4631153677884935399377024530346210794791022275756506115802227905926997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH3)) = q11EdgeS004G013082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P00AtanDown ^ 2) 2 3 q11EdgeS004G013082P00AtanH3 q11EdgeS004G013082P00AtanH2 q11EdgeS004G013082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9eb5fb4a23259791 : q11EdgeS004G013082P00AtanH1 = N3.frac (145998999820492431390176010144126920219766119367413388844710193205854438997731483751038989947) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanH1_exact : hsum (-q11EdgeS004G013082P00AtanDown ^ 2) 1 5 = q11EdgeS004G013082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge8 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (-226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P00AtanH1 = N3.frac (145998999820492431390176010144126920219766119367413388844710193205854438997731483751038989947) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9eb5fb4a23259791
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P00AtanH2 = N3.frac (4631153677884935399377024530346210794791022275756506115802227905926997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f821d8fe9a5cd347
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-226624896117161298289 : Int) * (4631153677884935399377024530346210794791022275756506115802227905926997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-1049534721153282962327412987925065781136755300346384248086195481914961078934384726575008133 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH2) = N3.frac (-1049534721153282962327412987925065781136755300346384248086195481914961078934384726575008133) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-1049534721153282962327412987925065781136755300346384248086195481914961078934384726575008133 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (145998999820492431390176010144126920219766119367413388844710193205854438997731483751038989947 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH2)) = N3.frac (145998999820492431390176010144126920219766119367413388844710193205854438997731483751038989947) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (145998999820492431390176010144126920219766119367413388844710193205854438997731483751038989947 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (145998999820492431390176010144126920219766119367413388844710193205854438997731483751038989947 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH2)) = q11EdgeS004G013082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P00AtanDown ^ 2) 1 4 q11EdgeS004G013082P00AtanH2 q11EdgeS004G013082P00AtanH1 q11EdgeS004G013082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fad358371d1f5d65 : q11EdgeS004G013082P00AtanH0 = N3.frac (8299917842327275557567889329374475080278989054807237663667820025829498669675699919910625364558134965122940665143477) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanH0_exact : hsum (-q11EdgeS004G013082P00AtanDown ^ 2) 0 6 = q11EdgeS004G013082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge8 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (-226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P00AtanH0 = N3.frac (8299917842327275557567889329374475080278989054807237663667820025829498669675699919910625364558134965122940665143477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fad358371d1f5d65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P00AtanH1 = N3.frac (145998999820492431390176010144126920219766119367413388844710193205854438997731483751038989947) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9eb5fb4a23259791
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-226624896117161298289 : Int) * (145998999820492431390176010144126920219766119367413388844710193205854438997731483751038989947 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-33087008167528548300450144929578986774312737927306568780961507722224104874949174849532873550765956226849739300683 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH1) = N3.frac (-33087008167528548300450144929578986774312737927306568780961507722224104874949174849532873550765956226849739300683) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-33087008167528548300450144929578986774312737927306568780961507722224104874949174849532873550765956226849739300683 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8299917842327275557567889329374475080278989054807237663667820025829498669675699919910625364558134965122940665143477 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH1)) = N3.frac (8299917842327275557567889329374475080278989054807237663667820025829498669675699919910625364558134965122940665143477) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8299917842327275557567889329374475080278989054807237663667820025829498669675699919910625364558134965122940665143477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8299917842327275557567889329374475080278989054807237663667820025829498669675699919910625364558134965122940665143477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P00AtanDown ^ 2)) * q11EdgeS004G013082P00AtanH1)) = q11EdgeS004G013082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P00AtanDown ^ 2) 0 5 q11EdgeS004G013082P00AtanH1 q11EdgeS004G013082P00AtanH0 q11EdgeS004G013082P00AtanH1_exact hBridge33
theorem q11EdgeS004G013082P00AtanP0_exact : (q11EdgeS004G013082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2673bc5c416a12f6 : q11EdgeS004G013082P00AtanP1 = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanP1_exact : (q11EdgeS004G013082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G013082P00AtanP1 = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2673bc5c416a12f6
  have hBridge2 : q11EdgeS004G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge10 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (226624896117161298289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P00AtanP0 * (q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226624896117161298289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (226624896117161298289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P00AtanP0 * (q11EdgeS004G013082P00AtanDown ^ 2)) = q11EdgeS004G013082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00AtanDown ^ 2) 0 q11EdgeS004G013082P00AtanP0 q11EdgeS004G013082P00AtanP1 q11EdgeS004G013082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3ef1c54b877a9ea0 : q11EdgeS004G013082P00AtanP2 = N3.frac (51358843540114150093665975704764034327521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanP2_exact : (q11EdgeS004G013082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G013082P00AtanP2 = N3.frac (51358843540114150093665975704764034327521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3ef1c54b877a9ea0
  have hBridge2 : q11EdgeS004G013082P00AtanP1 = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2673bc5c416a12f6
  have hBridge3 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge10 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226624896117161298289 : Int) * (226624896117161298289 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (51358843540114150093665975704764034327521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P00AtanP1 * (q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (51358843540114150093665975704764034327521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51358843540114150093665975704764034327521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (51358843540114150093665975704764034327521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P00AtanP1 * (q11EdgeS004G013082P00AtanDown ^ 2)) = q11EdgeS004G013082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00AtanDown ^ 2) 1 q11EdgeS004G013082P00AtanP1 q11EdgeS004G013082P00AtanP2 q11EdgeS004G013082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_854cf46585cf1d97 : q11EdgeS004G013082P00AtanP3 = N3.frac (11639192581975909880886836679064392653090962587021723402911569) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanP3_exact : (q11EdgeS004G013082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G013082P00AtanP3 = N3.frac (11639192581975909880886836679064392653090962587021723402911569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_854cf46585cf1d97
  have hBridge2 : q11EdgeS004G013082P00AtanP2 = N3.frac (51358843540114150093665975704764034327521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3ef1c54b877a9ea0
  have hBridge3 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge10 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51358843540114150093665975704764034327521 : Int) * (226624896117161298289 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (11639192581975909880886836679064392653090962587021723402911569 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P00AtanP2 * (q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (11639192581975909880886836679064392653090962587021723402911569) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11639192581975909880886836679064392653090962587021723402911569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (11639192581975909880886836679064392653090962587021723402911569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P00AtanP2 * (q11EdgeS004G013082P00AtanDown ^ 2)) = q11EdgeS004G013082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00AtanDown ^ 2) 2 q11EdgeS004G013082P00AtanP2 q11EdgeS004G013082P00AtanP3 q11EdgeS004G013082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3151862414b980c0 : q11EdgeS004G013082P00AtanP4 = N3.frac (2637730809777924965201347412728718494319392943891099381433791677553198466698005441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanP4_exact : (q11EdgeS004G013082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G013082P00AtanP4 = N3.frac (2637730809777924965201347412728718494319392943891099381433791677553198466698005441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3151862414b980c0
  have hBridge2 : q11EdgeS004G013082P00AtanP3 = N3.frac (11639192581975909880886836679064392653090962587021723402911569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_854cf46585cf1d97
  have hBridge3 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge10 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11639192581975909880886836679064392653090962587021723402911569 : Int) * (226624896117161298289 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2637730809777924965201347412728718494319392943891099381433791677553198466698005441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P00AtanP3 * (q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (2637730809777924965201347412728718494319392943891099381433791677553198466698005441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2637730809777924965201347412728718494319392943891099381433791677553198466698005441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2637730809777924965201347412728718494319392943891099381433791677553198466698005441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P00AtanP3 * (q11EdgeS004G013082P00AtanDown ^ 2)) = q11EdgeS004G013082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00AtanDown ^ 2) 3 q11EdgeS004G013082P00AtanP3 q11EdgeS004G013082P00AtanP4 q11EdgeS004G013082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a490b1554f0c69e9 : q11EdgeS004G013082P00AtanP5 = N3.frac (597775470750957994545035961164929914155836799642119581379724304771466992220890937696881584354345990449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanP5_exact : (q11EdgeS004G013082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G013082P00AtanP5 = N3.frac (597775470750957994545035961164929914155836799642119581379724304771466992220890937696881584354345990449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a490b1554f0c69e9
  have hBridge2 : q11EdgeS004G013082P00AtanP4 = N3.frac (2637730809777924965201347412728718494319392943891099381433791677553198466698005441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3151862414b980c0
  have hBridge3 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge10 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2637730809777924965201347412728718494319392943891099381433791677553198466698005441 : Int) * (226624896117161298289 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (597775470750957994545035961164929914155836799642119581379724304771466992220890937696881584354345990449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P00AtanP4 * (q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (597775470750957994545035961164929914155836799642119581379724304771466992220890937696881584354345990449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (597775470750957994545035961164929914155836799642119581379724304771466992220890937696881584354345990449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (597775470750957994545035961164929914155836799642119581379724304771466992220890937696881584354345990449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P00AtanP4 * (q11EdgeS004G013082P00AtanDown ^ 2)) = q11EdgeS004G013082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00AtanDown ^ 2) 4 q11EdgeS004G013082P00AtanP4 q11EdgeS004G013082P00AtanP5 q11EdgeS004G013082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41db2ed15aa57f3a : q11EdgeS004G013082P00AtanP6 = N3.frac (135470803960323047652637726446662473733131616110059346263017057799743700327405208034607714307460145203172064364506434041761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanP6_exact : (q11EdgeS004G013082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G013082P00AtanP6 = N3.frac (135470803960323047652637726446662473733131616110059346263017057799743700327405208034607714307460145203172064364506434041761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_41db2ed15aa57f3a
  have hBridge2 : q11EdgeS004G013082P00AtanP5 = N3.frac (597775470750957994545035961164929914155836799642119581379724304771466992220890937696881584354345990449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a490b1554f0c69e9
  have hBridge3 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15054065767 : Int) * (15054065767 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (226624896117161298289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P00AtanDown ^ 2) = (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanDown) := pow_two q11EdgeS004G013082P00AtanDown
  have hBridge10 : (q11EdgeS004G013082P00AtanDown ^ 2) = N3.frac (226624896117161298289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (597775470750957994545035961164929914155836799642119581379724304771466992220890937696881584354345990449 : Int) * (226624896117161298289 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (135470803960323047652637726446662473733131616110059346263017057799743700327405208034607714307460145203172064364506434041761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P00AtanP5 * (q11EdgeS004G013082P00AtanDown ^ 2)) = N3.frac (135470803960323047652637726446662473733131616110059346263017057799743700327405208034607714307460145203172064364506434041761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135470803960323047652637726446662473733131616110059346263017057799743700327405208034607714307460145203172064364506434041761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (135470803960323047652637726446662473733131616110059346263017057799743700327405208034607714307460145203172064364506434041761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P00AtanP5 * (q11EdgeS004G013082P00AtanDown ^ 2)) = q11EdgeS004G013082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P00AtanDown ^ 2) 5 q11EdgeS004G013082P00AtanP5 q11EdgeS004G013082P00AtanP6 q11EdgeS004G013082P00AtanP5_exact hBridge19
def q11EdgeS004G013082P00AtanSeries : QI := ⟨((2360191715594277470181725257801060507023033336538084639817502298467689583939399006222029008215310227793651773713052070281484397783694014757257508421 : Rat) / (3465 * 2 ^ 481)), ((2360191715615040371408495338383864443420353672425516254683895494889079610624826468095242055684223129610298567603928153964988319628198175405920586171 : Rat) / (3465 * 2 ^ 481))⟩
def q11EdgeS004G013082P00AtanShifted : QI := ⟨((730513658129073979069758742936654469855234655294445001338409396732843318751156277510100746178313220706357067640761462613280507303078678393092560088029734745690421 : Rat) / (330448150634765625 * 2 ^ 481)), ((730513658131054083637290091688693767791127644786133243284064148193750923620649321155351133348051499411144725996411037122307904755418504637636969524533615783816907 : Rat) / (330448150634765625 * 2 ^ 481))⟩
def q11EdgeS004G013082P00AtanPositive : QI := ⟨((2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733 : Rat) / (330448150634765625 * 2 ^ 481)), ((2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059 : Rat) / (330448150634765625 * 2 ^ 481))⟩
def q11EdgeS004G013082P00AtanValue : QI := ⟨((1337797600463 : Rat) / 1099511627776), ((1337797600465 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0e14cdc81ef6f29f : q11EdgeS004G013082P00AtanSeries.lo = N3.frac (2360191715594277470181725257801060507023033336538084639817502298467689583939399006222029008215310227793651773713052070281484397783694014757257508421) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3a65fbc677b9892 : q11EdgeS004G013082P00AtanSeries.hi = N3.frac (2360191715615040371408495338383864443420353672425516254683895494889079610624826468095242055684223129610298567603928153964988319628198175405920586171) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanSeries_exact : atser q11EdgeS004G013082P00AtanRatio = q11EdgeS004G013082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082P00AtanRatio q11EdgeS004G013082P00AtanDown q11EdgeS004G013082P00AtanUp q11EdgeS004G013082P00AtanH0 q11EdgeS004G013082P00AtanP6 q11EdgeS004G013082P00AtanSeries
    q11EdgeS004G013082P00AtanDown_exact q11EdgeS004G013082P00AtanUp_exact q11EdgeS004G013082P00AtanH0_exact q11EdgeS004G013082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P00AtanDown = N3.frac (15054065767) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G013082P00AtanUp = N3.frac (120432526137) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082P00AtanH0 = N3.frac (8299917842327275557567889329374475080278989054807237663667820025829498669675699919910625364558134965122940665143477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fad358371d1f5d65
  have hBridge7 : q11EdgeS004G013082P00AtanP6 = N3.frac (135470803960323047652637726446662473733131616110059346263017057799743700327405208034607714307460145203172064364506434041761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_41db2ed15aa57f3a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (15054065767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15054065767 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G013082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15054065767 : Int) * (8299917842327275557567889329374475080278989054807237663667820025829498669675699919910625364558134965122940665143477 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (124947509059091542581558600531780872829622505939341323296454789110356911701936995156091187000156514659823000013508627249051859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanH0) = N3.frac (124947509059091542581558600531780872829622505939341323296454789110356911701936995156091187000156514659823000013508627249051859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15054065767 : Int) * (135470803960323047652637726446662473733131616110059346263017057799743700327405208034607714307460145203172064364506434041761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2039386392327067217928683304953412097229473355787830108916484467960181980472697434211301343230051884619921833960436918559317718495687 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanP6) = N3.frac (2039386392327067217928683304953412097229473355787830108916484467960181980472697434211301343230051884619921833960436918559317718495687) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2039386392327067217928683304953412097229473355787830108916484467960181980472697434211301343230051884619921833960436918559317718495687 : Int) * 1 * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (156875876332851324456052561919493238248421027368294623762806497535398613882515187247023180248465529586147833381572070658409055268899 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanP6) / (13 : Rat)) = N3.frac (156875876332851324456052561919493238248421027368294623762806497535398613882515187247023180248465529586147833381572070658409055268899) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((124947509059091542581558600531780872829622505939341323296454789110356911701936995156091187000156514659823000013508627249051859 : Int) * ((1 * 2 ^ 481 : Nat) : Int) - (156875876332851324456052561919493238248421027368294623762806497535398613882515187247023180248465529586147833381572070658409055268899 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (2360191715594277470181725257801060507023033336538084639817502298467689583939399006222029008215310227793651773713052070281484397783694014757257508421 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanH0) - ((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanP6) / (13 : Rat))) = N3.frac (2360191715594277470181725257801060507023033336538084639817502298467689583939399006222029008215310227793651773713052070281484397783694014757257508421) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((124947509059091542581558600531780872829622505939341323296454789110356911701936995156091187000156514659823000013508627249051859 : Int) * ((1 * 2 ^ 481 : Nat) : Int) + (156875876332851324456052561919493238248421027368294623762806497535398613882515187247023180248465529586147833381572070658409055268899 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (2360191715595364620004711917479540951277135424679146197537164580210365832967319318616234838462932098432773639833084074766818692233356789510270978491 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanH0) + ((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanP6) / (13 : Rat))) = N3.frac (2360191715595364620004711917479540951277135424679146197537164580210365832967319318616234838462932098432773639833084074766818692233356789510270978491) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((120432526137 : Int) * 137438953472 - (15054065767 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G013082P00AtanUp - q11EdgeS004G013082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((2360191715595364620004711917479540951277135424679146197537164580210365832967319318616234838462932098432773639833084074766818692233356789510270978491 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 481 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (2360191715615040371408495338383864443420353672425516254683895494889079610624826468095242055684223129610298567603928153964988319628198175405920586171 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanH0) + ((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P00AtanUp - q11EdgeS004G013082P00AtanDown)) = N3.frac (2360191715615040371408495338383864443420353672425516254683895494889079610624826468095242055684223129610298567603928153964988319628198175405920586171) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G013082P00AtanSeries.lo = N3.frac (2360191715594277470181725257801060507023033336538084639817502298467689583939399006222029008215310227793651773713052070281484397783694014757257508421) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0e14cdc81ef6f29f
  have hBridge52 : q11EdgeS004G013082P00AtanSeries.hi = N3.frac (2360191715615040371408495338383864443420353672425516254683895494889079610624826468095242055684223129610298567603928153964988319628198175405920586171) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f3a65fbc677b9892
  have hInt53 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (2360191715594277470181725257801060507023033336538084639817502298467689583939399006222029008215310227793651773713052070281484397783694014757257508421 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (2360191715594277470181725257801060507023033336538084639817502298467689583939399006222029008215310227793651773713052070281484397783694014757257508421 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanH0) - ((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanP6) / (13 : Rat))) = q11EdgeS004G013082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (2360191715615040371408495338383864443420353672425516254683895494889079610624826468095242055684223129610298567603928153964988319628198175405920586171 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (2360191715615040371408495338383864443420353672425516254683895494889079610624826468095242055684223129610298567603928153964988319628198175405920586171 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanH0) + ((q11EdgeS004G013082P00AtanDown * q11EdgeS004G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P00AtanUp - q11EdgeS004G013082P00AtanDown)) = q11EdgeS004G013082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_51c950b710d0be56 : q11EdgeS004G013082P00AtanShifted.lo = N3.frac (730513658129073979069758742936654469855234655294445001338409396732843318751156277510100746178313220706357067640761462613280507303078678393092560088029734745690421) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a2521c38c089dee : q11EdgeS004G013082P00AtanShifted.hi = N3.frac (730513658131054083637290091688693767791127644786133243284064148193750923620649321155351133348051499411144725996411037122307904755418504637636969524533615783816907) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanShifted_exact : atanS q11EdgeS004G013082P00AtanReduced = q11EdgeS004G013082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082P00AtanReduced q11EdgeS004G013082P00AtanRatio q11EdgeS004G013082P00AtanIndex q11EdgeS004G013082P00AtanSeries q11EdgeS004G013082P00AtanShifted
    q11EdgeS004G013082P00AtanIndex_exact q11EdgeS004G013082P00AtanRatio_exact q11EdgeS004G013082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082P00AtanSeries.lo = N3.frac (2360191715594277470181725257801060507023033336538084639817502298467689583939399006222029008215310227793651773713052070281484397783694014757257508421) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0e14cdc81ef6f29f
  have hBridge9 : q11EdgeS004G013082P00AtanSeries.hi = N3.frac (2360191715615040371408495338383864443420353672425516254683895494889079610624826468095242055684223129610298567603928153964988319628198175405920586171) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f3a65fbc677b9892
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) + (2360191715594277470181725257801060507023033336538084639817502298467689583939399006222029008215310227793651773713052070281484397783694014757257508421 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (730513658129073979069758742936654469855234655294445001338409396732843318751156277510100746178313220706357067640761462613280507303078678393092560088029734745690421 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G013082P00AtanSeries.lo) = N3.frac (730513658129073979069758742936654469855234655294445001338409396732843318751156277510100746178313220706357067640761462613280507303078678393092560088029734745690421) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) + (2360191715615040371408495338383864443420353672425516254683895494889079610624826468095242055684223129610298567603928153964988319628198175405920586171 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (730513658131054083637290091688693767791127644786133243284064148193750923620649321155351133348051499411144725996411037122307904755418504637636969524533615783816907 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G013082P00AtanSeries.hi) = N3.frac (730513658131054083637290091688693767791127644786133243284064148193750923620649321155351133348051499411144725996411037122307904755418504637636969524533615783816907) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082P00AtanShifted.lo = N3.frac (730513658129073979069758742936654469855234655294445001338409396732843318751156277510100746178313220706357067640761462613280507303078678393092560088029734745690421) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51c950b710d0be56
  have hBridge21 : q11EdgeS004G013082P00AtanShifted.hi = N3.frac (730513658131054083637290091688693767791127644786133243284064148193750923620649321155351133348051499411144725996411037122307904755418504637636969524533615783816907) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2a2521c38c089dee
  have hInt22 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (730513658129073979069758742936654469855234655294445001338409396732843318751156277510100746178313220706357067640761462613280507303078678393092560088029734745690421 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (730513658129073979069758742936654469855234655294445001338409396732843318751156277510100746178313220706357067640761462613280507303078678393092560088029734745690421 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G013082P00AtanSeries.lo) = q11EdgeS004G013082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (730513658131054083637290091688693767791127644786133243284064148193750923620649321155351133348051499411144725996411037122307904755418504637636969524533615783816907 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (730513658131054083637290091688693767791127644786133243284064148193750923620649321155351133348051499411144725996411037122307904755418504637636969524533615783816907 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G013082P00AtanSeries.hi) = q11EdgeS004G013082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8d361fbb40da96f8 : q11EdgeS004G013082P00AtanPositive.lo = N3.frac (2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c0f98cc065962a2 : q11EdgeS004G013082P00AtanPositive.hi = N3.frac (2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P00AtanPositive_exact : atanP q11EdgeS004G013082P00AtanMagnitude = q11EdgeS004G013082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082P00AtanMagnitude q11EdgeS004G013082P00AtanReduced q11EdgeS004G013082P00AtanShifted q11EdgeS004G013082P00AtanPositive
    q11EdgeS004G013082P00AtanReduced_exact q11EdgeS004G013082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P00AtanMagnitude = N3.frac (10549873883899813265799) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (10549873883899813265799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6650059427849813265798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082P00AtanShifted.lo = N3.frac (730513658129073979069758742936654469855234655294445001338409396732843318751156277510100746178313220706357067640761462613280507303078678393092560088029734745690421) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51c950b710d0be56
  have hBridge24 : q11EdgeS004G013082P00AtanShifted.hi = N3.frac (730513658131054083637290091688693767791127644786133243284064148193750923620649321155351133348051499411144725996411037122307904755418504637636969524533615783816907) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2a2521c38c089dee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) - (730513658131054083637290091688693767791127644786133243284064148193750923620649321155351133348051499411144725996411037122307904755418504637636969524533615783816907 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P00AtanShifted.hi) = N3.frac (2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) - (730513658129073979069758742936654469855234655294445001338409396732843318751156277510100746178313220706357067640761462613280507303078678393092560088029734745690421 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P00AtanShifted.lo) = N3.frac (2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082P00AtanPositive.lo = N3.frac (2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d361fbb40da96f8
  have hBridge46 : q11EdgeS004G013082P00AtanPositive.hi = N3.frac (2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5c0f98cc065962a2
  have hInt47 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P00AtanShifted.hi) = q11EdgeS004G013082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P00AtanShifted.lo) = q11EdgeS004G013082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082P00AtanValue_exact : atanI q11EdgeS004G013082P00AtanArgument = q11EdgeS004G013082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082P00AtanArgument q11EdgeS004G013082P00AtanMagnitude q11EdgeS004G013082P00AtanPositive q11EdgeS004G013082P00AtanValue
    q11EdgeS004G013082P00AtanMagnitude_exact q11EdgeS004G013082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P00AtanArgument = N3.frac (10549873883899813265799) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (10549873883899813265799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10549873883899813265799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P00AtanPositive.lo = N3.frac (2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d361fbb40da96f8
  have hBridge10 : q11EdgeS004G013082P00AtanPositive.hi = N3.frac (2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5c0f98cc065962a2
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1337797600463 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) ≤ (2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249243672865475423354046389197574016154742587033104524429645180897200865672908600917482432099770191072012531985789545723362861434917380659792902840647963333623808 rfl
  have hInt13 : (2510278035668405654758349127224239423148841700045783479426722873632231432914119679133262543934790697927720604287123090309970448137667305277044772489524054347239733 : Int) * 1099511627776 < ((1337797600463 : Int)+1) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1813908397531885012463144620559147718735030317235947034585052631202620811537038579585763998700667675152047586944201975793957244256750921606575097159352036666376191 rfl
  have hBridge14 : (rdn q11EdgeS004G013082P00AtanPositive.lo) = N3.frac (1337797600463) 1099511627776 := root129_rdn_cert (1337797600463 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1337797600465 : Int)-1) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) < (2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 363239610023499228160461632050492352925602469181294763845401524750704241213930913049593760567298397812841511846130164111116135842215531375914944542344650669686783 rfl
  have hInt17 : (2510278035670385759336196236328265523263820644586255330046826489614484295578686211839012039490578712535024494796774854150118146184657089129175782454486276896698059 : Int) * 1099511627776 ≤ (1337797600465 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1699912460373861207656729377706229381964170435087756795169296287349117435996016267453652670233139468411218607083861357406203969849452770890453055457655349330313216 rfl
  have hBridge18 : (rup q11EdgeS004G013082P00AtanPositive.hi) = N3.frac (1337797600465) 1099511627776 := root129_rup_cert (1337797600465 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082P00AtanValue.lo = N3.frac (1337797600463) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082P00AtanValue.hi = N3.frac (1337797600465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1337797600463 : Int) * 1099511627776 = (1337797600463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082P00AtanPositive.lo) = q11EdgeS004G013082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1337797600465 : Int) * 1099511627776 = (1337797600465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082P00AtanPositive.hi) = q11EdgeS004G013082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082P00 : EV := ⟨⟨((19583213487 : Rat) / 68719476736), ((78332853949 : Rat) / 274877906944)⟩, ⟨((24084837101 : Rat) / 34359738368), ((770714787233 : Rat) / 1099511627776)⟩, ⟨((1337797600463 : Rat) / 1099511627776), ((1337797600465 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082P00AtU_exact : edge q11EdgeS004G013082P00U q11EdgeS004G013082Y = q11EdgeS004G013082P00 := by
  refine q11Edge082_exact q11EdgeS004G013082P00U q11EdgeS004G013082Y q11EdgeS004G013082P00LogArgument q11EdgeS004G013082P00AtanArgument q11EdgeS004G013082P00LogValue q11EdgeS004G013082P00AtanValue q11EdgeS004G013082P00
    q11EdgeS004G013082P00LogArgument_exact q11EdgeS004G013082P00AtanArgument_exact q11EdgeS004G013082P00LogValue_exact q11EdgeS004G013082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P00U = N3.frac (10549873883899813265799) (5580025277611661005000) := rfl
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
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (10549873883899813265799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10549873883899813265799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082P00LogValue.lo = N3.frac (24084837101) (17179869184) := rfl
  have hBridge25 : q11EdgeS004G013082P00LogValue.hi = N3.frac (770714787233) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (24084837101 : Int) * (34359738368 : Int) = (24084837101 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.lo) = N3.frac (24084837101) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (770714787233 : Int) * (1099511627776 : Int) = (770714787233 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.hi) = N3.frac (770714787233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082P00AtanValue.lo = N3.frac (1337797600463) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082P00AtanValue.hi = N3.frac (1337797600465) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((24084837101 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10274901267 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.lo) - (1 : Rat)) = N3.frac (-10274901267) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (191728208625563240037707939840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10549873883899813265799 : Int) * (-10274901267 : Int) * (191728208625563240037707939840000 : Int) = (-108398912536372402225821552867333 : Int) * 5580025277611661005000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS004G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.lo) - (1 : Rat))) = N3.frac (-108398912536372402225821552867333) (191728208625563240037707939840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (1337797600463 : Int) * (9586410431278162001885396992 : Int) = (8151816283679077458048671875 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082P00AtanValue.lo) = N3.frac (8151816283679077458048671875) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (191728208625563240037707939840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (191728208625563240037707939840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-108398912536372402225821552867333 : Int) * 9586410431278162001885396992 + (8151816283679077458048671875 : Int) * 191728208625563240037707939840000) * (191728208625563240037707939840000 : Int) = (54637413137209146935151884632667 : Int) * 191728208625563240037707939840000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P00AtanValue.lo)) = N3.frac (54637413137209146935151884632667) (191728208625563240037707939840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((770714787233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-328796840543 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.hi) - (1 : Rat)) = N3.frac (-328796840543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10549873883899813265799 : Int) * (-328796840543 : Int) * (6135302676018023681206654074880000 : Int) = (-3468765201153366997342389878488857 : Int) * 5580025277611661005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.hi) - (1 : Rat))) = N3.frac (-3468765201153366997342389878488857) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (1337797600465 : Int) * (9586410431278162001885396992 : Int) = (8151816283691264378223828125 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082P00AtanValue.hi) = N3.frac (8151816283691264378223828125) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3468765201153366997342389878488857 : Int) * 9586410431278162001885396992 + (8151816283691264378223828125 : Int) * 6135302676018023681206654074880000) * (6135302676018023681206654074880000 : Int) = (1748397220409042204720860121511143 : Int) * 6135302676018023681206654074880000 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P00AtanValue.hi)) = N3.frac (1748397220409042204720860121511143) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (191728208625563240037707939840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (313331415792 : Int) * 191728208625563240037707939840000 ≤ (54637413137209146935151884632667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50959575979441929591091040878592 rfl
  have hInt80 : (54637413137209146935151884632667 : Int) * 1099511627776 < ((313331415792 : Int)+1) * 191728208625563240037707939840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140768632646121310446616898961407 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P00AtanValue.lo))) = N3.frac (313331415792) 1099511627776 := root129_rdn_cert (313331415792 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6135302676018023681206654074880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((313331415796 : Int)-1) * 6135302676018023681206654074880000 < (1748397220409042204720860121511143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3400290091398088648565648122707967 rfl
  have hInt84 : (1748397220409042204720860121511143 : Int) * 1099511627776 ≤ (313331415796 : Int) * 6135302676018023681206654074880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2735012584619935032641005952172032 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P00AtanValue.hi))) = N3.frac (313331415796) 1099511627776 := root129_rup_cert (313331415796 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082P00.g.lo = N3.frac (19583213487) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (313331415792 : Int) * 68719476736 = (19583213487 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P00AtanValue.lo))) = q11EdgeS004G013082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082P00.g.hi = N3.frac (78332853949) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (313331415796 : Int) * 274877906944 = (78332853949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P00AtanValue.hi))) = q11EdgeS004G013082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082P00.l.lo = N3.frac (24084837101) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (24084837101 : Int) * 34359738368 = (24084837101 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.lo) = q11EdgeS004G013082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082P00.l.hi = N3.frac (770714787233) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (770714787233 : Int) * 1099511627776 = (770714787233 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P00LogValue.hi) = q11EdgeS004G013082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082P00.a.lo = N3.frac (1337797600463) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1337797600463 : Int) * 1099511627776 = (1337797600463 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082P00AtanValue.lo = q11EdgeS004G013082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082P00.a.hi = N3.frac (1337797600465) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1337797600465 : Int) * 1099511627776 = (1337797600465 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082P00AtanValue.hi = q11EdgeS004G013082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082P00_exact : edge (q11EdgeS004G013082X - pinnedEdge 0) q11EdgeS004G013082Y = q11EdgeS004G013082P00 := by
  rw [q11EdgeS004G013082P00U_exact]
  exact q11EdgeS004G013082P00AtU_exact

end Li2Lean.P0.Q11Data
end
