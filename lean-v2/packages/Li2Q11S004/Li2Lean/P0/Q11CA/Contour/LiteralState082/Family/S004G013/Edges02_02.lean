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
def q11EdgeS004G013082P02U : Rat := ((9154867564496898014549 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082P02LogArgument : Rat := ((99020152915093922509870688014134738215673401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082P02AtanArgument : Rat := ((9154867564496898014549 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082P02U_exact : q11EdgeS004G013082X - pinnedEdge 2 = q11EdgeS004G013082P02U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 32 - (16 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (9154867564496898014549 : Int) * 5580025277611661005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G013082X - pinnedEdge 2) = N3.frac (9154867564496898014549) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082P02U = N3.frac (9154867564496898014549) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9154867564496898014549 : Int) * 5580025277611661005000 = (9154867564496898014549 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X - pinnedEdge 2) = q11EdgeS004G013082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082P02LogArgument_exact : q11EdgeS004G013082P02U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082P02LogArgument := by
  have hBridge1 : q11EdgeS004G013082P02U = N3.frac (9154867564496898014549) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9154867564496898014549 : Int) * (9154867564496898014549 : Int) * (31136682098785094467084575955037610025000000 : Int) = (83811600123477365128268188014134738215673401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082P02U * q11EdgeS004G013082P02U) = N3.frac (83811600123477365128268188014134738215673401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02U ^ 2) = (q11EdgeS004G013082P02U * q11EdgeS004G013082P02U) := pow_two q11EdgeS004G013082P02U
  have hBridge8 : (q11EdgeS004G013082P02U ^ 2) = N3.frac (83811600123477365128268188014134738215673401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((83811600123477365128268188014134738215673401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (99020152915093922509870688014134738215673401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082P02U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (99020152915093922509870688014134738215673401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082P02LogArgument = N3.frac (99020152915093922509870688014134738215673401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99020152915093922509870688014134738215673401 : Int) * 31136682098785094467084575955037610025000000 = (99020152915093922509870688014134738215673401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082P02U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082P02AtanArgument_exact : q11EdgeS004G013082P02U / q11EdgeS004G013082Y = q11EdgeS004G013082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G013082P02U = N3.frac (9154867564496898014549) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9154867564496898014549 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (9154867564496898014549 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082P02U / q11EdgeS004G013082Y) = N3.frac (9154867564496898014549) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082P02AtanArgument = N3.frac (9154867564496898014549) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9154867564496898014549 : Int) * 3899814456050000000000 = (9154867564496898014549 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082P02U / q11EdgeS004G013082Y) = q11EdgeS004G013082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082P02LogK : Int := 2
def q11EdgeS004G013082P02LogDown : Rat := ((874160332569 : Rat) / 1099511627776)
def q11EdgeS004G013082P02LogUp : Rat := ((437080166285 : Rat) / 549755813888)
def q11EdgeS004G013082P02LogY : Rat := ((-225351295207 : Rat) / 1973671960345)
theorem q11EdgeS004G013082P02LogK_exact : logRed q11EdgeS004G013082P02LogArgument = q11EdgeS004G013082P02LogK := by
  have hBridge1 : q11EdgeS004G013082P02LogArgument = N3.frac (99020152915093922509870688014134738215673401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5113146070331482418539268121239741852113399 : Int) * 99020152915093922509870688014134738215673401 + (16260708323228511166437593692398349774379112 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082P02LogArgument.num = (99020152915093922509870688014134738215673401 : Int) ∧ q11EdgeS004G013082P02LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (-5113146070331482418539268121239741852113399) (16260708323228511166437593692398349774379112) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 99020152915093922509870688014134738215673401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (99020152915093922509870688014134738215673401 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 99020152915093922509870688014134738215673401 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (99020152915093922509870688014134738215673401 : Int) * 1 * (124546728395140377868338303820150440100000000 : Int) = (99020152915093922509870688014134738215673401 : Int) * 31136682098785094467084575955037610025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082P02LogArgument / pow2z (2 : Int)) = N3.frac (99020152915093922509870688014134738215673401) (124546728395140377868338303820150440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (99020152915093922509870688014134738215673401 : Int) * 3 ≤ (4 : Int) * 124546728395140377868338303820150440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201126454835279743943741151238197545752979797 rfl
  have hBridge42 : (q11EdgeS004G013082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (124546728395140377868338303820150440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124546728395140377868338303820150440099999999 rfl
  have hInt45 : (2 : Int) * 124546728395140377868338303820150440100000000 ≤ (99020152915093922509870688014134738215673401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47967001955001011792935456402103334447020203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G013082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 99020152915093922509870688014134738215673401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G013082P02LogDown_exact : rdn (q11EdgeS004G013082P02LogArgument / pow2z q11EdgeS004G013082P02LogK) = q11EdgeS004G013082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P02LogArgument = N3.frac (99020152915093922509870688014134738215673401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (124546728395140377868338303820150440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99020152915093922509870688014134738215673401 : Int) * 1 * (124546728395140377868338303820150440100000000 : Int) = (99020152915093922509870688014134738215673401 : Int) * 31136682098785094467084575955037610025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P02LogArgument / pow2z q11EdgeS004G013082P02LogK) = N3.frac (99020152915093922509870688014134738215673401) (124546728395140377868338303820150440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (124546728395140377868338303820150440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (874160332569 : Int) * 124546728395140377868338303820150440100000000 ≤ (99020152915093922509870688014134738215673401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26521897925788642866267030274981272595986176 rfl
  have hInt18 : (99020152915093922509870688014134738215673401 : Int) * 1099511627776 < ((874160332569 : Int)+1) * 124546728395140377868338303820150440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98024830469351735002071273545169167504013823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082P02LogArgument / pow2z q11EdgeS004G013082P02LogK)) = N3.frac (874160332569) 1099511627776 := root129_rdn_cert (874160332569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P02LogDown = N3.frac (874160332569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (874160332569 : Int) * 1099511627776 = (874160332569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082P02LogArgument / pow2z q11EdgeS004G013082P02LogK)) = q11EdgeS004G013082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P02LogUp_exact : rup (q11EdgeS004G013082P02LogArgument / pow2z q11EdgeS004G013082P02LogK) = q11EdgeS004G013082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P02LogArgument = N3.frac (99020152915093922509870688014134738215673401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (124546728395140377868338303820150440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99020152915093922509870688014134738215673401 : Int) * 1 * (124546728395140377868338303820150440100000000 : Int) = (99020152915093922509870688014134738215673401 : Int) * 31136682098785094467084575955037610025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P02LogArgument / pow2z q11EdgeS004G013082P02LogK) = N3.frac (99020152915093922509870688014134738215673401) (124546728395140377868338303820150440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (124546728395140377868338303820150440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((874160332570 : Int)-1) * 124546728395140377868338303820150440100000000 < (99020152915093922509870688014134738215673401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26521897925788642866267030274981272595986175 rfl
  have hInt18 : (99020152915093922509870688014134738215673401 : Int) * 1099511627776 ≤ (874160332570 : Int) * 124546728395140377868338303820150440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98024830469351735002071273545169167504013824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082P02LogArgument / pow2z q11EdgeS004G013082P02LogK)) = N3.frac (874160332570) 1099511627776 := root129_rup_cert (874160332570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P02LogUp = N3.frac (437080166285) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (874160332570 : Int) * 549755813888 = (437080166285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082P02LogArgument / pow2z q11EdgeS004G013082P02LogK)) = q11EdgeS004G013082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P02LogY_exact : logCoordinate q11EdgeS004G013082P02LogDown = q11EdgeS004G013082P02LogY := by
  have hBridge1 : q11EdgeS004G013082P02LogDown = N3.frac (874160332569) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((874160332569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-225351295207 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082P02LogDown - (1 : Rat)) = N3.frac (-225351295207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((874160332569 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1973671960345 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082P02LogDown + (1 : Rat)) = N3.frac (1973671960345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-225351295207 : Int) * 1099511627776 * (1973671960345 : Int) = (-225351295207 : Int) * 1099511627776 * (1973671960345 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082P02LogDown - (1 : Rat)) / (q11EdgeS004G013082P02LogDown + (1 : Rat))) = N3.frac (-225351295207) (1973671960345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082P02LogDown = ((q11EdgeS004G013082P02LogDown - (1 : Rat)) / (q11EdgeS004G013082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082P02LogDown = N3.frac (-225351295207) (1973671960345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt23 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-225351295207 : Int) * 1973671960345 = (-225351295207 : Int) * 1973671960345 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082P02LogDown = q11EdgeS004G013082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082P02LogH0 : Rat := ((624282212439711111038380182795754077410058097644510201990416120135242764489751550488292417850080518078186624918818994373927612 : Rat) / 621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125)
def q11EdgeS004G013082P02LogH1 : Rat := ((53607718024955207131159878572883030870405888941743993915727981416102432286624084791010468543777165063 : Rat) / 159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125)
def q11EdgeS004G013082P02LogH2 : Rat := ((8269505609627757971763815667618394673578392900479943298122464111516429868512 : Rat) / 40962180017585684318949114055369935009961604574059456223524065894666861453125)
def q11EdgeS004G013082P02LogH3 : Rat := ((1517619933821852210174274104167830425003183277371663 : Rat) / 10515577280740713684100791002669200262188334956783125)
def q11EdgeS004G013082P02LogH4 : Rat := ((43306239933836079928264916 : Rat) / 385642719698155449999383475)
def q11EdgeS004G013082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P02LogP1 : Rat := ((50783206251472461172849 : Rat) / 3895381007052075252519025)
def q11EdgeS004G013082P02LogP2 : Rat := ((2578934037179591661373983476118047852654776801 : Rat) / 15173993190102039948197389614241270219607986950625)
def q11EdgeS004G013082P02LogP3 : Rat := ((130966539119033751867420829361548409608797067055594564836702776276049 : Rat) / 59108484873861016333259904841803658023032618432986228316773543859548140625)
def q11EdgeS004G013082P02LogP4 : Rat := ((6650900768123427465589741510507888022877381137754598993105986729600684446223695563127793601 : Rat) / 230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625)
def q11EdgeS004G013082P02LogP5 : Rat := ((337754065465688635587491958011084670091711950434283450926755379066807054058976219064648332384911474734598057139249 : Rat) / 896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625)
def q11EdgeS004G013082P02LogP6 : Rat := ((17152234368817398026690819839617861556127971589159879970305906423497116516686719294550485016761645446695975885950511423320105300251050401 : Rat) / 3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625)
theorem q11EdgeS004G013082P02LogH6_exact : hsum (q11EdgeS004G013082P02LogY ^ 2) 6 0 = q11EdgeS004G013082P02LogH6 := by
  have hBridge1 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt2 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge6 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge8 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082P02LogH5_exact : hsum (q11EdgeS004G013082P02LogY ^ 2) 5 1 = q11EdgeS004G013082P02LogH5 := by
  have hBridge1 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt2 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge6 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge8 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50783206251472461172849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3895381007052075252519025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH6)) = q11EdgeS004G013082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 5 0 q11EdgeS004G013082P02LogH6 q11EdgeS004G013082P02LogH5 q11EdgeS004G013082P02LogH6_exact hBridge32
theorem q11EdgeS004G013082P02LogH4_exact : hsum (q11EdgeS004G013082P02LogY ^ 2) 4 2 = q11EdgeS004G013082P02LogH4 := by
  have hBridge1 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt2 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge6 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge8 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P02LogH4 = N3.frac (43306239933836079928264916) (385642719698155449999383475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42849191077572827777709275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50783206251472461172849 : Int) * (1 : Int) * (42849191077572827777709275 : Int) = (50783206251472461172849 : Int) * 3895381007052075252519025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH5) = N3.frac (50783206251472461172849) (42849191077572827777709275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42849191077572827777709275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (385642719698155449999383475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42849191077572827777709275 + (50783206251472461172849 : Int) * 9) * (385642719698155449999383475 : Int) = (43306239933836079928264916 : Int) * 9 * 42849191077572827777709275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH5)) = N3.frac (43306239933836079928264916) (385642719698155449999383475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (385642719698155449999383475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (385642719698155449999383475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43306239933836079928264916 : Int) * 385642719698155449999383475 = (43306239933836079928264916 : Int) * 385642719698155449999383475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH5)) = q11EdgeS004G013082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 4 1 q11EdgeS004G013082P02LogH5 q11EdgeS004G013082P02LogH4 q11EdgeS004G013082P02LogH5_exact hBridge32
theorem q11EdgeS004G013082P02LogH3_exact : hsum (q11EdgeS004G013082P02LogY ^ 2) 3 3 = q11EdgeS004G013082P02LogH3 := by
  have hBridge1 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt2 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge6 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge8 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P02LogH3 = N3.frac (1517619933821852210174274104167830425003183277371663) (10515577280740713684100791002669200262188334956783125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P02LogH4 = N3.frac (43306239933836079928264916) (385642719698155449999383475) := rfl
  have hInt19 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (385642719698155449999383475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1502225325820101954871541571809885751741190708111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50783206251472461172849 : Int) * (43306239933836079928264916 : Int) * (1502225325820101954871541571809885751741190708111875 : Int) = (2199229714535750757533218908277810465998938465684 : Int) * 3895381007052075252519025 * 385642719698155449999383475 := rfl
  have hBridge23 : ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH4) = N3.frac (2199229714535750757533218908277810465998938465684) (1502225325820101954871541571809885751741190708111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1502225325820101954871541571809885751741190708111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10515577280740713684100791002669200262188334956783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1502225325820101954871541571809885751741190708111875 + (2199229714535750757533218908277810465998938465684 : Int) * 7) * (10515577280740713684100791002669200262188334956783125 : Int) = (1517619933821852210174274104167830425003183277371663 : Int) * 7 * 1502225325820101954871541571809885751741190708111875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH4)) = N3.frac (1517619933821852210174274104167830425003183277371663) (10515577280740713684100791002669200262188334956783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10515577280740713684100791002669200262188334956783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10515577280740713684100791002669200262188334956783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1517619933821852210174274104167830425003183277371663 : Int) * 10515577280740713684100791002669200262188334956783125 = (1517619933821852210174274104167830425003183277371663 : Int) * 10515577280740713684100791002669200262188334956783125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH4)) = q11EdgeS004G013082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 3 2 q11EdgeS004G013082P02LogH4 q11EdgeS004G013082P02LogH3 q11EdgeS004G013082P02LogH4_exact hBridge32
theorem q11EdgeS004G013082P02LogH2_exact : hsum (q11EdgeS004G013082P02LogY ^ 2) 2 4 = q11EdgeS004G013082P02LogH2 := by
  have hBridge1 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt2 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge6 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge8 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P02LogH2 = N3.frac (8269505609627757971763815667618394673578392900479943298122464111516429868512) (40962180017585684318949114055369935009961604574059456223524065894666861453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P02LogH3 = N3.frac (1517619933821852210174274104167830425003183277371663) (10515577280740713684100791002669200262188334956783125) := rfl
  have hInt19 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10515577280740713684100791002669200262188334956783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40962180017585684318949114055369935009961604574059456223524065894666861453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50783206251472461172849 : Int) * (1517619933821852210174274104167830425003183277371663 : Int) * (40962180017585684318949114055369935009961604574059456223524065894666861453125 : Int) = (77069606110621107973992856544407671586071985668052053417650932583057577887 : Int) * 3895381007052075252519025 * 10515577280740713684100791002669200262188334956783125 := rfl
  have hBridge23 : ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH3) = N3.frac (77069606110621107973992856544407671586071985668052053417650932583057577887) (40962180017585684318949114055369935009961604574059456223524065894666861453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40962180017585684318949114055369935009961604574059456223524065894666861453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40962180017585684318949114055369935009961604574059456223524065894666861453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40962180017585684318949114055369935009961604574059456223524065894666861453125 + (77069606110621107973992856544407671586071985668052053417650932583057577887 : Int) * 5) * (40962180017585684318949114055369935009961604574059456223524065894666861453125 : Int) = (8269505609627757971763815667618394673578392900479943298122464111516429868512 : Int) * 5 * 40962180017585684318949114055369935009961604574059456223524065894666861453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH3)) = N3.frac (8269505609627757971763815667618394673578392900479943298122464111516429868512) (40962180017585684318949114055369935009961604574059456223524065894666861453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40962180017585684318949114055369935009961604574059456223524065894666861453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40962180017585684318949114055369935009961604574059456223524065894666861453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8269505609627757971763815667618394673578392900479943298122464111516429868512 : Int) * 40962180017585684318949114055369935009961604574059456223524065894666861453125 = (8269505609627757971763815667618394673578392900479943298122464111516429868512 : Int) * 40962180017585684318949114055369935009961604574059456223524065894666861453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH3)) = q11EdgeS004G013082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 2 3 q11EdgeS004G013082P02LogH3 q11EdgeS004G013082P02LogH2 q11EdgeS004G013082P02LogH3_exact hBridge32
theorem q11EdgeS004G013082P02LogH1_exact : hsum (q11EdgeS004G013082P02LogY ^ 2) 1 5 = q11EdgeS004G013082P02LogH1 := by
  have hBridge1 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt2 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge6 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge8 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P02LogH1 = N3.frac (53607718024955207131159878572883030870405888941743993915727981416102432286624084791010468543777165063) (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P02LogH2 = N3.frac (8269505609627757971763815667618394673578392900479943298122464111516429868512) (40962180017585684318949114055369935009961604574059456223524065894666861453125) := rfl
  have hInt19 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40962180017585684318949114055369935009961604574059456223524065894666861453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50783206251472461172849 : Int) * (8269505609627757971763815667618394673578392900479943298122464111516429868512 : Int) * (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 : Int) = (419952008971434944733997400585056040445393775580232499418843564977116279041582669652122434374430688 : Int) * 3895381007052075252519025 * 40962180017585684318949114055369935009961604574059456223524065894666861453125 := rfl
  have hBridge23 : ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH2) = N3.frac (419952008971434944733997400585056040445393775580232499418843564977116279041582669652122434374430688) (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 + (419952008971434944733997400585056040445393775580232499418843564977116279041582669652122434374430688 : Int) * 3) * (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 : Int) = (53607718024955207131159878572883030870405888941743993915727981416102432286624084791010468543777165063 : Int) * 3 * 159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH2)) = N3.frac (53607718024955207131159878572883030870405888941743993915727981416102432286624084791010468543777165063) (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53607718024955207131159878572883030870405888941743993915727981416102432286624084791010468543777165063 : Int) * 159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 = (53607718024955207131159878572883030870405888941743993915727981416102432286624084791010468543777165063 : Int) * 159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH2)) = q11EdgeS004G013082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 1 4 q11EdgeS004G013082P02LogH2 q11EdgeS004G013082P02LogH1 q11EdgeS004G013082P02LogH2_exact hBridge32
theorem q11EdgeS004G013082P02LogH0_exact : hsum (q11EdgeS004G013082P02LogY ^ 2) 0 6 = q11EdgeS004G013082P02LogH0 := by
  have hBridge1 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt2 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge6 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge8 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P02LogH0 = N3.frac (624282212439711111038380182795754077410058097644510201990416120135242764489751550488292417850080518078186624918818994373927612) (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P02LogH1 = N3.frac (53607718024955207131159878572883030870405888941743993915727981416102432286624084791010468543777165063) (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125) := rfl
  have hInt19 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50783206251472461172849 : Int) * (53607718024955207131159878572883030870405888941743993915727981416102432286624084791010468543777165063 : Int) * (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 : Int) = (2722371801132078214109946937434712017194099051305907206276995999866751233521891477498456874793915424998430389319169246974487 : Int) * 3895381007052075252519025 * 159563298047951316559277643516893924489881485498491284248927413553375948022747506364075038328208203125 := rfl
  have hBridge23 : ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH1) = N3.frac (2722371801132078214109946937434712017194099051305907206276995999866751233521891477498456874793915424998430389319169246974487) (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 + (2722371801132078214109946937434712017194099051305907206276995999866751233521891477498456874793915424998430389319169246974487 : Int) * 1) * (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 : Int) = (624282212439711111038380182795754077410058097644510201990416120135242764489751550488292417850080518078186624918818994373927612 : Int) * 1 * 621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH1)) = N3.frac (624282212439711111038380182795754077410058097644510201990416120135242764489751550488292417850080518078186624918818994373927612) (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (624282212439711111038380182795754077410058097644510201990416120135242764489751550488292417850080518078186624918818994373927612 : Int) * 621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 = (624282212439711111038380182795754077410058097644510201990416120135242764489751550488292417850080518078186624918818994373927612 : Int) * 621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P02LogY ^ 2) * q11EdgeS004G013082P02LogH1)) = q11EdgeS004G013082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 0 5 q11EdgeS004G013082P02LogH1 q11EdgeS004G013082P02LogH0 q11EdgeS004G013082P02LogH1_exact hBridge32
theorem q11EdgeS004G013082P02LogP0_exact : (q11EdgeS004G013082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P02LogP0 := by
  have hBridge1 : q11EdgeS004G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082P02LogP1_exact : (q11EdgeS004G013082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P02LogP1 := by
  have hBridge1 : q11EdgeS004G013082P02LogP1 = N3.frac (50783206251472461172849) (3895381007052075252519025) := rfl
  have hBridge2 : q11EdgeS004G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt4 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge8 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge10 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (50783206251472461172849 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1 * 3895381007052075252519025 := rfl
  have hBridge15 : (q11EdgeS004G013082P02LogP0 * (q11EdgeS004G013082P02LogY ^ 2)) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50783206251472461172849 : Int) * 3895381007052075252519025 = (50783206251472461172849 : Int) * 3895381007052075252519025 := rfl
  have hBridge19 : (q11EdgeS004G013082P02LogP0 * (q11EdgeS004G013082P02LogY ^ 2)) = q11EdgeS004G013082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 0 q11EdgeS004G013082P02LogP0 q11EdgeS004G013082P02LogP1 q11EdgeS004G013082P02LogP0_exact hBridge19
theorem q11EdgeS004G013082P02LogP2_exact : (q11EdgeS004G013082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P02LogP2 := by
  have hBridge1 : q11EdgeS004G013082P02LogP2 = N3.frac (2578934037179591661373983476118047852654776801) (15173993190102039948197389614241270219607986950625) := rfl
  have hBridge2 : q11EdgeS004G013082P02LogP1 = N3.frac (50783206251472461172849) (3895381007052075252519025) := rfl
  have hBridge3 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt4 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge8 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge10 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge9.trans hBridge8
  have hInt11 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15173993190102039948197389614241270219607986950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50783206251472461172849 : Int) * (50783206251472461172849 : Int) * (15173993190102039948197389614241270219607986950625 : Int) = (2578934037179591661373983476118047852654776801 : Int) * 3895381007052075252519025 * 3895381007052075252519025 := rfl
  have hBridge15 : (q11EdgeS004G013082P02LogP1 * (q11EdgeS004G013082P02LogY ^ 2)) = N3.frac (2578934037179591661373983476118047852654776801) (15173993190102039948197389614241270219607986950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15173993190102039948197389614241270219607986950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15173993190102039948197389614241270219607986950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2578934037179591661373983476118047852654776801 : Int) * 15173993190102039948197389614241270219607986950625 = (2578934037179591661373983476118047852654776801 : Int) * 15173993190102039948197389614241270219607986950625 := rfl
  have hBridge19 : (q11EdgeS004G013082P02LogP1 * (q11EdgeS004G013082P02LogY ^ 2)) = q11EdgeS004G013082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 1 q11EdgeS004G013082P02LogP1 q11EdgeS004G013082P02LogP2 q11EdgeS004G013082P02LogP1_exact hBridge19
theorem q11EdgeS004G013082P02LogP3_exact : (q11EdgeS004G013082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P02LogP3 := by
  have hBridge1 : q11EdgeS004G013082P02LogP3 = N3.frac (130966539119033751867420829361548409608797067055594564836702776276049) (59108484873861016333259904841803658023032618432986228316773543859548140625) := rfl
  have hBridge2 : q11EdgeS004G013082P02LogP2 = N3.frac (2578934037179591661373983476118047852654776801) (15173993190102039948197389614241270219607986950625) := rfl
  have hBridge3 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt4 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge8 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge10 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge9.trans hBridge8
  have hInt11 : (15173993190102039948197389614241270219607986950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59108484873861016333259904841803658023032618432986228316773543859548140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2578934037179591661373983476118047852654776801 : Int) * (50783206251472461172849 : Int) * (59108484873861016333259904841803658023032618432986228316773543859548140625 : Int) = (130966539119033751867420829361548409608797067055594564836702776276049 : Int) * 15173993190102039948197389614241270219607986950625 * 3895381007052075252519025 := rfl
  have hBridge15 : (q11EdgeS004G013082P02LogP2 * (q11EdgeS004G013082P02LogY ^ 2)) = N3.frac (130966539119033751867420829361548409608797067055594564836702776276049) (59108484873861016333259904841803658023032618432986228316773543859548140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59108484873861016333259904841803658023032618432986228316773543859548140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59108484873861016333259904841803658023032618432986228316773543859548140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130966539119033751867420829361548409608797067055594564836702776276049 : Int) * 59108484873861016333259904841803658023032618432986228316773543859548140625 = (130966539119033751867420829361548409608797067055594564836702776276049 : Int) * 59108484873861016333259904841803658023032618432986228316773543859548140625 := rfl
  have hBridge19 : (q11EdgeS004G013082P02LogP2 * (q11EdgeS004G013082P02LogY ^ 2)) = q11EdgeS004G013082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 2 q11EdgeS004G013082P02LogP2 q11EdgeS004G013082P02LogP3 q11EdgeS004G013082P02LogP2_exact hBridge19
theorem q11EdgeS004G013082P02LogP4_exact : (q11EdgeS004G013082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P02LogP4 := by
  have hBridge1 : q11EdgeS004G013082P02LogP4 = N3.frac (6650900768123427465589741510507888022877381137754598993105986729600684446223695563127793601) (230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625) := rfl
  have hBridge2 : q11EdgeS004G013082P02LogP3 = N3.frac (130966539119033751867420829361548409608797067055594564836702776276049) (59108484873861016333259904841803658023032618432986228316773543859548140625) := rfl
  have hBridge3 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt4 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge8 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge10 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge9.trans hBridge8
  have hInt11 : (59108484873861016333259904841803658023032618432986228316773543859548140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130966539119033751867420829361548409608797067055594564836702776276049 : Int) * (50783206251472461172849 : Int) * (230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625 : Int) = (6650900768123427465589741510507888022877381137754598993105986729600684446223695563127793601 : Int) * 59108484873861016333259904841803658023032618432986228316773543859548140625 * 3895381007052075252519025 := rfl
  have hBridge15 : (q11EdgeS004G013082P02LogP3 * (q11EdgeS004G013082P02LogY ^ 2)) = N3.frac (6650900768123427465589741510507888022877381137754598993105986729600684446223695563127793601) (230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6650900768123427465589741510507888022877381137754598993105986729600684446223695563127793601 : Int) * 230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625 = (6650900768123427465589741510507888022877381137754598993105986729600684446223695563127793601 : Int) * 230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625 := rfl
  have hBridge19 : (q11EdgeS004G013082P02LogP3 * (q11EdgeS004G013082P02LogY ^ 2)) = q11EdgeS004G013082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 3 q11EdgeS004G013082P02LogP3 q11EdgeS004G013082P02LogP4 q11EdgeS004G013082P02LogP3_exact hBridge19
theorem q11EdgeS004G013082P02LogP5_exact : (q11EdgeS004G013082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P02LogP5 := by
  have hBridge1 : q11EdgeS004G013082P02LogP5 = N3.frac (337754065465688635587491958011084670091711950434283450926755379066807054058976219064648332384911474734598057139249) (896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625) := rfl
  have hBridge2 : q11EdgeS004G013082P02LogP4 = N3.frac (6650900768123427465589741510507888022877381137754598993105986729600684446223695563127793601) (230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625) := rfl
  have hBridge3 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt4 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge8 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge10 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge9.trans hBridge8
  have hInt11 : (230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6650900768123427465589741510507888022877381137754598993105986729600684446223695563127793601 : Int) * (50783206251472461172849 : Int) * (896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625 : Int) = (337754065465688635587491958011084670091711950434283450926755379066807054058976219064648332384911474734598057139249 : Int) * 230250069333263083058120697715575648614547598121921045092247350004871497868322520005880286187890625 * 3895381007052075252519025 := rfl
  have hBridge15 : (q11EdgeS004G013082P02LogP4 * (q11EdgeS004G013082P02LogY ^ 2)) = N3.frac (337754065465688635587491958011084670091711950434283450926755379066807054058976219064648332384911474734598057139249) (896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (337754065465688635587491958011084670091711950434283450926755379066807054058976219064648332384911474734598057139249 : Int) * 896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625 = (337754065465688635587491958011084670091711950434283450926755379066807054058976219064648332384911474734598057139249 : Int) * 896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625 := rfl
  have hBridge19 : (q11EdgeS004G013082P02LogP4 * (q11EdgeS004G013082P02LogY ^ 2)) = q11EdgeS004G013082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 4 q11EdgeS004G013082P02LogP4 q11EdgeS004G013082P02LogP5 q11EdgeS004G013082P02LogP4_exact hBridge19
theorem q11EdgeS004G013082P02LogP6_exact : (q11EdgeS004G013082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P02LogP6 := by
  have hBridge1 : q11EdgeS004G013082P02LogP6 = N3.frac (17152234368817398026690819839617861556127971589159879970305906423497116516686719294550485016761645446695975885950511423320105300251050401) (3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625) := rfl
  have hBridge2 : q11EdgeS004G013082P02LogP5 = N3.frac (337754065465688635587491958011084670091711950434283450926755379066807054058976219064648332384911474734598057139249) (896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625) := rfl
  have hBridge3 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hInt4 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge8 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge10 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge9.trans hBridge8
  have hInt11 : (896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (337754065465688635587491958011084670091711950434283450926755379066807054058976219064648332384911474734598057139249 : Int) * (50783206251472461172849 : Int) * (3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625 : Int) = (17152234368817398026690819839617861556127971589159879970305906423497116516686719294550485016761645446695975885950511423320105300251050401 : Int) * 896911746953216497581919532263087107349010098980092777466290222417570004698744096696672382359720927349477914183982431640625 * 3895381007052075252519025 := rfl
  have hBridge15 : (q11EdgeS004G013082P02LogP5 * (q11EdgeS004G013082P02LogY ^ 2)) = N3.frac (17152234368817398026690819839617861556127971589159879970305906423497116516686719294550485016761645446695975885950511423320105300251050401) (3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17152234368817398026690819839617861556127971589159879970305906423497116516686719294550485016761645446695975885950511423320105300251050401 : Int) * 3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625 = (17152234368817398026690819839617861556127971589159879970305906423497116516686719294550485016761645446695975885950511423320105300251050401 : Int) * 3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625 := rfl
  have hBridge19 : (q11EdgeS004G013082P02LogP5 * (q11EdgeS004G013082P02LogY ^ 2)) = q11EdgeS004G013082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02LogY ^ 2) 5 q11EdgeS004G013082P02LogP5 q11EdgeS004G013082P02LogP6 q11EdgeS004G013082P02LogP5_exact hBridge19
def q11EdgeS004G013082P02LogPositive : QI := ⟨((636032721861 : Rat) / 549755813888), ((1272065443727 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P02LogPositive_exact : logPos q11EdgeS004G013082P02LogArgument q11EdgeS004G013082P02LogK = q11EdgeS004G013082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082P02LogArgument q11EdgeS004G013082P02LogK q11EdgeS004G013082P02LogDown q11EdgeS004G013082P02LogUp q11EdgeS004G013082P02LogY q11EdgeS004G013082P02LogH0 q11EdgeS004G013082P02LogP6 q11EdgeS004G013082P02LogPositive
    q11EdgeS004G013082P02LogDown_exact q11EdgeS004G013082P02LogUp_exact q11EdgeS004G013082P02LogY_exact q11EdgeS004G013082P02LogH0_exact q11EdgeS004G013082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P02LogDown = N3.frac (874160332569) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P02LogUp = N3.frac (437080166285) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082P02LogY = N3.frac (-225351295207) (1973671960345) := rfl
  have hBridge7 : q11EdgeS004G013082P02LogH0 = N3.frac (624282212439711111038380182795754077410058097644510201990416120135242764489751550488292417850080518078186624918818994373927612) (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125) := rfl
  have hBridge8 : q11EdgeS004G013082P02LogP6 = N3.frac (17152234368817398026690819839617861556127971589159879970305906423497116516686719294550485016761645446695975885950511423320105300251050401) (3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (874160332569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874160332568 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1973671960345 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973671960344 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-225351295207 : Int) * 1 < (0 : Int) * 1973671960345 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225351295206 rfl
  have hBridge16 : q11EdgeS004G013082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G013082P02LogY) = N3.frac (225351295207) (1973671960345) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-225351295207) (1973671960345))
  have hInt18 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-225351295207 : Int) * (624282212439711111038380182795754077410058097644510201990416120135242764489751550488292417850080518078186624918818994373927612 : Int) * (1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 : Int) = (-140682805147980426273407968880304599684607932353308849871665462073368668985140778380173149652273291098156934419319761610957833435860555684 : Int) * 1973671960345 * 621559840638579032824270235858319365392863998593204294784139124135376013256229659010793960975286602653188194529499825126953125 := rfl
  have hBridge22 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0) = N3.frac (-140682805147980426273407968880304599684607932353308849871665462073368668985140778380173149652273291098156934419319761610957833435860555684) (1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-140682805147980426273407968880304599684607932353308849871665462073368668985140778380173149652273291098156934419319761610957833435860555684 : Int) * (1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 : Int) = (-281365610295960852546815937760609199369215864706617699743330924146737337970281556760346299304546582196313868838639523221915666871721111368 : Int) * 1 * 1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) = N3.frac (-281365610295960852546815937760609199369215864706617699743330924146737337970281556760346299304546582196313868838639523221915666871721111368) (1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6895640721374810007548633072068040635745783560493266353280240207179444683860621929404994784803052740783516386120598564997400516859703252242214365628306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (225351295207 : Int) * (17152234368817398026690819839617861556127971589159879970305906423497116516686719294550485016761645446695975885950511423320105300251050401 : Int) * (6895640721374810007548633072068040635745783560493266353280240207179444683860621929404994784803052740783516386120598564997400516859703252242214365628306884765625 : Int) = (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007 : Int) * 1973671960345 * 3493812984083456567949539373364482288097682236464243015186817756148287458058360800938196592953255978878396323473912976601694508509974801894775390625 := rfl
  have hBridge32 : ((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) = N3.frac (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007) (6895640721374810007548633072068040635745783560493266353280240207179444683860621929404994784803052740783516386120598564997400516859703252242214365628306884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1973671960345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-225351295207 : Int) * (-225351295207 : Int) * (3895381007052075252519025 : Int) = (50783206251472461172849 : Int) * 1973671960345 * 1973671960345 := rfl
  have hBridge37 : (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) = N3.frac (50783206251472461172849) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G013082P02LogY ^ 2) = (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogY) := pow_two q11EdgeS004G013082P02LogY
  have hBridge39 : (q11EdgeS004G013082P02LogY ^ 2) = N3.frac (50783206251472461172849) (3895381007052075252519025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3895381007052075252519025 - (50783206251472461172849 : Int) * 1) * (3895381007052075252519025 : Int) = (3844597800800602791346176 : Int) * 1 * 3895381007052075252519025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2)) = N3.frac (3844597800800602791346176) (3895381007052075252519025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6895640721374810007548633072068040635745783560493266353280240207179444683860621929404994784803052740783516386120598564997400516859703252242214365628306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3895381007052075252519025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6805743803883127038341973945066455330427799939280087353275198869907320513844017321886283087480121313322369910270876045739858014876301431428499688652800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3844597800800602791346176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007 : Int) * 3895381007052075252519025 * (6805743803883127038341973945066455330427799939280087353275198869907320513844017321886283087480121313322369910270876045739858014876301431428499688652800000000000 : Int) = (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007 : Int) * 6895640721374810007548633072068040635745783560493266353280240207179444683860621929404994784803052740783516386120598564997400516859703252242214365628306884765625 * (3844597800800602791346176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))) = N3.frac (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007) (6805743803883127038341973945066455330427799939280087353275198869907320513844017321886283087480121313322369910270876045739858014876301431428499688652800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6805743803883127038341973945066455330427799939280087353275198869907320513844017321886283087480121313322369910270876045739858014876301431428499688652800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3402871901941563519170986972533227665213899969640043676637599434953660256922008660943141543740060656661184955135438022869929007438150715714249844326400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007 : Int) * (3402871901941563519170986972533227665213899969640043676637599434953660256922008660943141543740060656661184955135438022869929007438150715714249844326400000000000 : Int) = (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007 : Int) * 1 * 6805743803883127038341973945066455330427799939280087353275198869907320513844017321886283087480121313322369910270876045739858014876301431428499688652800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2)))) = N3.frac (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007) (3402871901941563519170986972533227665213899969640043676637599434953660256922008660943141543740060656661184955135438022869929007438150715714249844326400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G013082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G013082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G013082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((437080166285 : Int) * 1099511627776 - (874160332569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G013082P02LogUp - q11EdgeS004G013082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (874160332569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (874160332569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (874160332569 : Int) = (1 : Int) * 1099511627776 * (874160332569 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G013082P02LogUp - q11EdgeS004G013082P02LogDown) / q11EdgeS004G013082P02LogDown) = N3.frac (1) (874160332569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3402871901941563519170986972533227665213899969640043676637599434953660256922008660943141543740060656661184955135438022869929007438150715714249844326400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17468075763300026065077733125670568681431353177485557540073010432762122652199644459508126591198978037527416103028581850732302238182507007333149200875520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-281365610295960852546815937760609199369215864706617699743330924146737337970281556760346299304546582196313868838639523221915666871721111368 : Int) * 3402871901941563519170986972533227665213899969640043676637599434953660256922008660943141543740060656661184955135438022869929007438150715714249844326400000000000 - (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007 : Int) * 1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125) * (17468075763300026065077733125670568681431353177485557540073010432762122652199644459508126591198978037527416103028581850732302238182507007333149200875520000000000 : Int) = (-4006435579889362263730146289642525265774873162967048020086632729549935035454859453946947532665397562940412507201720080465666349274411026880959466645868113859061 : Int) * 1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 * 3402871901941563519170986972533227665213899969640043676637599434953660256922008660943141543740060656661184955135438022869929007438150715714249844326400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))))) = N3.frac (-4006435579889362263730146289642525265774873162967048020086632729549935035454859453946947532665397562940412507201720080465666349274411026880959466645868113859061) (17468075763300026065077733125670568681431353177485557540073010432762122652199644459508126591198978037527416103028581850732302238182507007333149200875520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G013082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17468075763300026065077733125670568681431353177485557540073010432762122652199644459508126591198978037527416103028581850732302238182507007333149200875520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (852933386879884085208873687776883236398015291869411989261377462537213020126935764624420243710887599488643364405692473180288195223755224967438925824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4006435579889362263730146289642525265774873162967048020086632729549935035454859453946947532665397562940412507201720080465666349274411026880959466645868113859061 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 17468075763300026065077733125670568681431353177485557540073010432762122652199644459508126591198978037527416103028581850732302238182507007333149200875520000000000) * (852933386879884085208873687776883236398015291869411989261377462537213020126935764624420243710887599488643364405692473180288195223755224967438925824000000000000000000000 : Int) = (986790007343188136452215390629296280356795054981353363964666449768517247363528366170004195310210286704958361048580798479715885924775100470566159543077839784115120478591 : Int) * 17468075763300026065077733125670568681431353177485557540073010432762122652199644459508126591198978037527416103028581850732302238182507007333149200875520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))))) + ((q11EdgeS004G013082P02LogK : Rat) * L2.lo)) = N3.frac (986790007343188136452215390629296280356795054981353363964666449768517247363528366170004195310210286704958361048580798479715885924775100470566159543077839784115120478591) (852933386879884085208873687776883236398015291869411989261377462537213020126935764624420243710887599488643364405692473180288195223755224967438925824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3402871901941563519170986972533227665213899969640043676637599434953660256922008660943141543740060656661184955135438022869929007438150715714249844326400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-281365610295960852546815937760609199369215864706617699743330924146737337970281556760346299304546582196313868838639523221915666871721111368 : Int) * 3402871901941563519170986972533227665213899969640043676637599434953660256922008660943141543740060656661184955135438022869929007438150715714249844326400000000000 + (3865278230707020778190422206994577113605050925458877032309092712537216265465144421282589135377283906213452244653787063549234793575199830127586728007 : Int) * 1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125) * (262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000 : Int) = (-60096533697745181108423313144796553966745932569010542458778823880273425254092160504322580749103444717258085886468929561308312031329583245003811225848373351772837 : Int) * 1226755229144870076349491538300524695572010239177424842681685123745478879247113497883364610472981337156733022061249124790648262715673828125 * 3402871901941563519170986972533227665213899969640043676637599434953660256922008660943141543740060656661184955135438022869929007438150715714249844326400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))))) = N3.frac (-60096533697745181108423313144796553966745932569010542458778823880273425254092160504322580749103444717258085886468929561308312031329583245003811225848373351772837) (262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (874160332569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-60096533697745181108423313144796553966745932569010542458778823880273425254092160504322580749103444717258085886468929561308312031329583245003811225848373351772837 : Int) * 874160332569 + (1 : Int) * 262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000) * (262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000 : Int) = (-60096533697445440744227802928314984446491099645298705161556043996707016291551699288224442547457409305379672578183403206480575199336156350212527443397173351772837 : Int) * 262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000 * 874160332569 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))))) + ((q11EdgeS004G013082P02LogUp - q11EdgeS004G013082P02LogDown) / q11EdgeS004G013082P02LogDown)) = N3.frac (-60096533697445440744227802928314984446491099645298705161556043996707016291551699288224442547457409305379672578183403206480575199336156350212527443397173351772837) (262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G013082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2558800160639652255626621063330649709194045875608235967784132387611639060380807293873260731132662798465930093217077419540864585671265674902316777472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-60096533697445440744227802928314984446491099645298705161556043996707016291551699288224442547457409305379672578183403206480575199336156350212527443397173351772837 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000) * (2558800160639652255626621063330649709194045875608235967784132387611639060380807293873260731132662798465930093217077419540864585671265674902316777472000000000000000000000 : Int) = (2960370022038304577445009782134196412575114948078602398536444540144092523013176727747928934779161558088622727946312389009755494911736107159001541358103866679816772334467 : Int) * 262021136449500390976165996885058530221470297662283363101095156491431839782994666892621898867984670562911241545428727760984533572737605109997238013132800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))))) + ((q11EdgeS004G013082P02LogUp - q11EdgeS004G013082P02LogDown) / q11EdgeS004G013082P02LogDown)) + ((q11EdgeS004G013082P02LogK : Rat) * L2.hi)) = N3.frac (2960370022038304577445009782134196412575114948078602398536444540144092523013176727747928934779161558088622727946312389009755494911736107159001541358103866679816772334467) (2558800160639652255626621063330649709194045875608235967784132387611639060380807293873260731132662798465930093217077419540864585671265674902316777472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (852933386879884085208873687776883236398015291869411989261377462537213020126935764624420243710887599488643364405692473180288195223755224967438925824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1272065443722 : Int) * 852933386879884085208873687776883236398015291869411989261377462537213020126935764624420243710887599488643364405692473180288195223755224967438925824000000000000000000000 ≤ (986790007343188136452215390629296280356795054981353363964666449768517247363528366170004195310210286704958361048580798479715885924775100470566159543077839784115120478591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331739008835381098425788365657041712970353541242968214547024661597658111176595537188723481839877364288051232331352290010646481785011475268827537178148545189942568943616 rfl
  have hInt115 : (986790007343188136452215390629296280356795054981353363964666449768517247363528366170004195310210286704958361048580798479715885924775100470566159543077839784115120478591 : Int) * 1099511627776 < ((1272065443722 : Int)+1) * 852933386879884085208873687776883236398015291869411989261377462537213020126935764624420243710887599488643364405692473180288195223755224967438925824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521194378044502986783085322119841523427661750626443774714352800939554908950340227435696761871010235200592132074340183169641713438743749698611388645851454810057431056383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))))) + ((q11EdgeS004G013082P02LogK : Rat) * L2.lo))) = N3.frac (1272065443722) 1099511627776 := root129_rdn_cert (1272065443722 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2558800160639652255626621063330649709194045875608235967784132387611639060380807293873260731132662798465930093217077419540864585671265674902316777472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1272065443727 : Int)-1) * 2558800160639652255626621063330649709194045875608235967784132387611639060380807293873260731132662798465930093217077419540864585671265674902316777472000000000000000000000 < (2960370022038304577445009782134196412575114948078602398536444540144092523013176727747928934779161558088622727946312389009755494911736107159001541358103866679816772334467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369932825820057578852551082367483839422960310468609764251480863103347407899836537043778516009678748721409847566624592565740315898898349207687641333027954896214679355391 rfl
  have hInt119 : (2960370022038304577445009782134196412575114948078602398536444540144092523013176727747928934779161558088622727946312389009755494911736107159001541358103866679816772334467 : Int) * 1099511627776 ≤ (1272065443727 : Int) * 2558800160639652255626621063330649709194045875608235967784132387611639060380807293873260731132662798465930093217077419540864585671265674902316777472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2188867334819594676774069980963165869771085565139626203532651524508291652480970756829482215122984049744520245650452826975124269772367325694629136138972045103785320644608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))))) + ((q11EdgeS004G013082P02LogUp - q11EdgeS004G013082P02LogDown) / q11EdgeS004G013082P02LogDown)) + ((q11EdgeS004G013082P02LogK : Rat) * L2.hi))) = N3.frac (1272065443727) 1099511627776 := root129_rup_cert (1272065443727 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G013082P02LogPositive.lo = N3.frac (636032721861) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G013082P02LogPositive.hi = N3.frac (1272065443727) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1272065443722 : Int) * 549755813888 = (636032721861 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))))) + ((q11EdgeS004G013082P02LogK : Rat) * L2.lo))) = q11EdgeS004G013082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1272065443727 : Int) * 1099511627776 = (1272065443727 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G013082P02LogY * q11EdgeS004G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P02LogY) * q11EdgeS004G013082P02LogP6) / ((1 : Rat) - (q11EdgeS004G013082P02LogY ^ 2))))) + ((q11EdgeS004G013082P02LogUp - q11EdgeS004G013082P02LogDown) / q11EdgeS004G013082P02LogDown)) + ((q11EdgeS004G013082P02LogK : Rat) * L2.hi))) = q11EdgeS004G013082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G013082P02LogValue : QI := ⟨((636032721861 : Rat) / 549755813888), ((1272065443727 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P02LogValue_exact : logI q11EdgeS004G013082P02LogArgument = q11EdgeS004G013082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082P02LogArgument q11EdgeS004G013082P02LogK q11EdgeS004G013082P02LogPositive q11EdgeS004G013082P02LogValue q11EdgeS004G013082P02LogK_exact q11EdgeS004G013082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P02LogArgument = N3.frac (99020152915093922509870688014134738215673401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (99020152915093922509870688014134738215673401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99020152915093922509870688014134738215673400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P02LogPositive.lo = N3.frac (636032721861) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G013082P02LogPositive.hi = N3.frac (1272065443727) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G013082P02LogValue.lo = N3.frac (636032721861) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G013082P02LogValue.hi = N3.frac (1272065443727) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (636032721861 : Int) * 549755813888 = (636032721861 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G013082P02LogPositive.lo = q11EdgeS004G013082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1272065443727 : Int) * 1099511627776 = (1272065443727 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G013082P02LogPositive.hi = q11EdgeS004G013082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082P02AtanMagnitude : Rat := ((9154867564496898014549 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082P02AtanReduced : Rat := ((3899814456050000000000 : Rat) / 9154867564496898014549)
def q11EdgeS004G013082P02AtanRatio : Rat := ((-1355238652396898014549 : Rat) / 22209549585043796029098)
def q11EdgeS004G013082P02AtanDown : Rat := ((-33546395235 : Rat) / 549755813888)
def q11EdgeS004G013082P02AtanUp : Rat := ((-67092790469 : Rat) / 1099511627776)
def q11EdgeS004G013082P02AtanIndex : Nat := 2
theorem q11EdgeS004G013082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082P02AtanArgument = q11EdgeS004G013082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082P02AtanArgument = N3.frac (9154867564496898014549) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (9154867564496898014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9154867564496898014549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082P02AtanMagnitude = N3.frac (9154867564496898014549) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9154867564496898014549 : Int) * 3899814456050000000000 = (9154867564496898014549 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082P02AtanArgument = q11EdgeS004G013082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082P02AtanMagnitude = q11EdgeS004G013082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G013082P02AtanMagnitude = N3.frac (9154867564496898014549) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (9154867564496898014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5255053108446898014548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (9154867564496898014549 : Int) = (3899814456050000000000 : Int) * 1 * (9154867564496898014549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082P02AtanMagnitude) = N3.frac (3899814456050000000000) (9154867564496898014549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082P02AtanReduced = N3.frac (3899814456050000000000) (9154867564496898014549) := rfl
  have hInt14 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 9154867564496898014549 = (3899814456050000000000 : Int) * 9154867564496898014549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082P02AtanMagnitude) = q11EdgeS004G013082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082P02AtanIndex_exact : atIdx q11EdgeS004G013082P02AtanReduced = q11EdgeS004G013082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G013082P02AtanReduced = N3.frac (3899814456050000000000) (9154867564496898014549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9154867564496898014549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9154867564496898014548 rfl
  have hInt12 : (1 : Int) * 9154867564496898014549 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22043648083903101985451 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (9154867564496898014549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9154867564496898014548 rfl
  have hInt24 : (3 : Int) * 9154867564496898014549 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3733912954909305956353 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9154867564496898014549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9154867564496898014548 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3899814456050000000000 : Int) * 8 < (5 : Int) * 9154867564496898014549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14575822174084490072744 rfl
  have hBridge37 : q11EdgeS004G013082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G013082P02AtanIndex]
theorem q11EdgeS004G013082P02AtanRatio_exact : (q11EdgeS004G013082P02AtanReduced - (q11EdgeS004G013082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082P02AtanReduced * ((q11EdgeS004G013082P02AtanIndex : Rat) / 4)) = q11EdgeS004G013082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G013082P02AtanReduced = N3.frac (3899814456050000000000) (9154867564496898014549) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G013082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G013082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18309735128993796029098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 2 - (1 : Int) * 9154867564496898014549) * (18309735128993796029098 : Int) = (-1355238652396898014549 : Int) * 9154867564496898014549 * 2 := rfl
  have hBridge16 : (q11EdgeS004G013082P02AtanReduced - ((q11EdgeS004G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1355238652396898014549) (18309735128993796029098) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (1 : Int) * (9154867564496898014549 : Int) = (1949907228025000000000 : Int) * 9154867564496898014549 * 2 := rfl
  have hBridge22 : (q11EdgeS004G013082P02AtanReduced * ((q11EdgeS004G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1949907228025000000000) (9154867564496898014549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9154867564496898014549 + (1949907228025000000000 : Int) * 1) * (9154867564496898014549 : Int) = (11104774792521898014549 : Int) * 1 * 9154867564496898014549 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082P02AtanReduced * ((q11EdgeS004G013082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11104774792521898014549) (9154867564496898014549) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18309735128993796029098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9154867564496898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22209549585043796029098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11104774792521898014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1355238652396898014549 : Int) * 9154867564496898014549 * (22209549585043796029098 : Int) = (-1355238652396898014549 : Int) * 18309735128993796029098 * (11104774792521898014549 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P02AtanReduced - ((q11EdgeS004G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P02AtanReduced * ((q11EdgeS004G013082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1355238652396898014549) (22209549585043796029098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082P02AtanRatio = N3.frac (-1355238652396898014549) (22209549585043796029098) := rfl
  have hInt35 : (22209549585043796029098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22209549585043796029098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1355238652396898014549 : Int) * 22209549585043796029098 = (-1355238652396898014549 : Int) * 22209549585043796029098 := rfl
  have hBridge38 : ((q11EdgeS004G013082P02AtanReduced - ((q11EdgeS004G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P02AtanReduced * ((q11EdgeS004G013082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082P02AtanDown_exact : rdn q11EdgeS004G013082P02AtanRatio = q11EdgeS004G013082P02AtanDown := by
  have hBridge1 : q11EdgeS004G013082P02AtanRatio = N3.frac (-1355238652396898014549) (22209549585043796029098) := rfl
  have hInt2 : 0 < (22209549585043796029098 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-67092790470 : Int) * 22209549585043796029098 ≤ (-1355238652396898014549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20552872763856616583036 rfl
  have hInt4 : (-1355238652396898014549 : Int) * 1099511627776 < ((-67092790470 : Int)+1) * 22209549585043796029098 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1656676821187179446061 rfl
  have hBridge5 : (rdn q11EdgeS004G013082P02AtanRatio) = N3.frac (-67092790470) 1099511627776 := root129_rdn_cert (-67092790470 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67092790470 : Int) * 549755813888 = (-33546395235 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082P02AtanRatio) = q11EdgeS004G013082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082P02AtanUp_exact : rup q11EdgeS004G013082P02AtanRatio = q11EdgeS004G013082P02AtanUp := by
  have hBridge1 : q11EdgeS004G013082P02AtanRatio = N3.frac (-1355238652396898014549) (22209549585043796029098) := rfl
  have hInt2 : 0 < (22209549585043796029098 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-67092790469 : Int)-1) * 22209549585043796029098 < (-1355238652396898014549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20552872763856616583035 rfl
  have hInt4 : (-1355238652396898014549 : Int) * 1099511627776 ≤ (-67092790469 : Int) * 22209549585043796029098 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1656676821187179446062 rfl
  have hBridge5 : (rup q11EdgeS004G013082P02AtanRatio) = N3.frac (-67092790469) 1099511627776 := root129_rup_cert (-67092790469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P02AtanUp = N3.frac (-67092790469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67092790469 : Int) * 1099511627776 = (-67092790469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082P02AtanRatio) = q11EdgeS004G013082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082P02AtanH0 : Rat := ((193932621979991560322443752432329164255008631682318907348314375680216336305254493190049292894391340734731723900517581473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G013082P02AtanH1 : Rat := ((641033324072938729111608338999960799054910391148794417086761922627415497939709437799434079702837 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G013082P02AtanH2 : Rat := ((2120100485769006673726672675347634095623156536256490978734945807821878293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G013082P02AtanH3 : Rat := ((1001881330457086803044965453927158831684107820471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G013082P02AtanH4 : Rat := ((3314417758240864754094959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G013082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P02AtanP1 : Rat := ((1125360633262830705225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G013082P02AtanP2 : Rat := ((1266436554897719346676764794459070842300625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G013082P02AtanP3 : Rat := ((1425197843406895107078997479115755206732404288175733030208265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G013082P02AtanP4 : Rat := ((1603861547581204108534806741724285356943415501747300825035223966643105307842875390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G013082P02AtanP5 : Rat := ((1804922646851887536116958586200379978148951367102933809247502185982488124938347358078155928034766103515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G013082P02AtanP6 : Rat := ((2031188892851664707038046103841252560343394901589031945641762271937153189307108132238444964415604151492179198695562070556640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G013082P02AtanH6_exact : hsum (-q11EdgeS004G013082P02AtanDown ^ 2) 6 0 = q11EdgeS004G013082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge8 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (-1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082P02AtanH5_exact : hsum (-q11EdgeS004G013082P02AtanDown ^ 2) 5 1 = q11EdgeS004G013082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge8 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (-1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1125360633262830705225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH6)) = q11EdgeS004G013082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P02AtanDown ^ 2) 5 0 q11EdgeS004G013082P02AtanH6 q11EdgeS004G013082P02AtanH5 q11EdgeS004G013082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_662074ca89bd7b0c : q11EdgeS004G013082P02AtanH4 = N3.frac (3314417758240864754094959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanH4_exact : hsum (-q11EdgeS004G013082P02AtanDown ^ 2) 4 2 = q11EdgeS004G013082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge8 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (-1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P02AtanH4 = N3.frac (3314417758240864754094959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_662074ca89bd7b0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1125360633262830705225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1125360633262830705225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH5) = N3.frac (-1125360633262830705225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1125360633262830705225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314417758240864754094959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH5)) = N3.frac (3314417758240864754094959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314417758240864754094959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314417758240864754094959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH5)) = q11EdgeS004G013082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P02AtanDown ^ 2) 4 1 q11EdgeS004G013082P02AtanH5 q11EdgeS004G013082P02AtanH4 q11EdgeS004G013082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9b28f93419749c98 : q11EdgeS004G013082P02AtanH3 = N3.frac (1001881330457086803044965453927158831684107820471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanH3_exact : hsum (-q11EdgeS004G013082P02AtanDown ^ 2) 3 3 = q11EdgeS004G013082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge8 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (-1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P02AtanH3 = N3.frac (1001881330457086803044965453927158831684107820471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b28f93419749c98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P02AtanH4 = N3.frac (3314417758240864754094959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_662074ca89bd7b0c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1125360633262830705225 : Int) * (3314417758240864754094959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-414435029701279031438266937897963475620828975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH4) = N3.frac (-414435029701279031438266937897963475620828975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-414435029701279031438266937897963475620828975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001881330457086803044965453927158831684107820471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH4)) = N3.frac (1001881330457086803044965453927158831684107820471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001881330457086803044965453927158831684107820471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001881330457086803044965453927158831684107820471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH4)) = q11EdgeS004G013082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P02AtanDown ^ 2) 3 2 q11EdgeS004G013082P02AtanH4 q11EdgeS004G013082P02AtanH3 q11EdgeS004G013082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c19d334b7ee40435 : q11EdgeS004G013082P02AtanH2 = N3.frac (2120100485769006673726672675347634095623156536256490978734945807821878293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanH2_exact : hsum (-q11EdgeS004G013082P02AtanDown ^ 2) 2 4 = q11EdgeS004G013082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge8 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (-1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P02AtanH2 = N3.frac (2120100485769006673726672675347634095623156536256490978734945807821878293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c19d334b7ee40435
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P02AtanH3 = N3.frac (1001881330457086803044965453927158831684107820471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b28f93419749c98
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1125360633262830705225 : Int) * (1001881330457086803044965453927158831684107820471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1127477808497394560646426046737948746357005434397616051022330621660975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH3) = N3.frac (-1127477808497394560646426046737948746357005434397616051022330621660975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1127477808497394560646426046737948746357005434397616051022330621660975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120100485769006673726672675347634095623156536256490978734945807821878293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH3)) = N3.frac (2120100485769006673726672675347634095623156536256490978734945807821878293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120100485769006673726672675347634095623156536256490978734945807821878293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120100485769006673726672675347634095623156536256490978734945807821878293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH3)) = q11EdgeS004G013082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P02AtanDown ^ 2) 2 3 q11EdgeS004G013082P02AtanH3 q11EdgeS004G013082P02AtanH2 q11EdgeS004G013082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_76efef51edf8cc40 : q11EdgeS004G013082P02AtanH1 = N3.frac (641033324072938729111608338999960799054910391148794417086761922627415497939709437799434079702837) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanH1_exact : hsum (-q11EdgeS004G013082P02AtanDown ^ 2) 1 5 = q11EdgeS004G013082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge8 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (-1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P02AtanH1 = N3.frac (641033324072938729111608338999960799054910391148794417086761922627415497939709437799434079702837) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_76efef51edf8cc40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P02AtanH2 = N3.frac (2120100485769006673726672675347634095623156536256490978734945807821878293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c19d334b7ee40435
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1125360633262830705225 : Int) * (2120100485769006673726672675347634095623156536256490978734945807821878293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-477175525049168869589761186283265971811442822097516291290561991787176318416284212386661836185 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH2) = N3.frac (-477175525049168869589761186283265971811442822097516291290561991787176318416284212386661836185) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-477175525049168869589761186283265971811442822097516291290561991787176318416284212386661836185 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641033324072938729111608338999960799054910391148794417086761922627415497939709437799434079702837 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH2)) = N3.frac (641033324072938729111608338999960799054910391148794417086761922627415497939709437799434079702837) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641033324072938729111608338999960799054910391148794417086761922627415497939709437799434079702837 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641033324072938729111608338999960799054910391148794417086761922627415497939709437799434079702837 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH2)) = q11EdgeS004G013082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P02AtanDown ^ 2) 1 4 q11EdgeS004G013082P02AtanH2 q11EdgeS004G013082P02AtanH1 q11EdgeS004G013082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e67186ce9f48a27e : q11EdgeS004G013082P02AtanH0 = N3.frac (193932621979991560322443752432329164255008631682318907348314375680216336305254493190049292894391340734731723900517581473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanH0_exact : hsum (-q11EdgeS004G013082P02AtanDown ^ 2) 0 6 = q11EdgeS004G013082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge8 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (-1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P02AtanH0 = N3.frac (193932621979991560322443752432329164255008631682318907348314375680216336305254493190049292894391340734731723900517581473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e67186ce9f48a27e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P02AtanH1 = N3.frac (641033324072938729111608338999960799054910391148794417086761922627415497939709437799434079702837) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_76efef51edf8cc40
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1125360633262830705225 : Int) * (641033324072938729111608338999960799054910391148794417086761922627415497939709437799434079702837 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-240464555840433235667357181178564576424323442534813831334814215906580584683760703000211209681523543163338835714407775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH1) = N3.frac (-240464555840433235667357181178564576424323442534813831334814215906580584683760703000211209681523543163338835714407775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-240464555840433235667357181178564576424323442534813831334814215906580584683760703000211209681523543163338835714407775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193932621979991560322443752432329164255008631682318907348314375680216336305254493190049292894391340734731723900517581473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH1)) = N3.frac (193932621979991560322443752432329164255008631682318907348314375680216336305254493190049292894391340734731723900517581473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193932621979991560322443752432329164255008631682318907348314375680216336305254493190049292894391340734731723900517581473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193932621979991560322443752432329164255008631682318907348314375680216336305254493190049292894391340734731723900517581473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P02AtanDown ^ 2)) * q11EdgeS004G013082P02AtanH1)) = q11EdgeS004G013082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P02AtanDown ^ 2) 0 5 q11EdgeS004G013082P02AtanH1 q11EdgeS004G013082P02AtanH0 q11EdgeS004G013082P02AtanH1_exact hBridge33
theorem q11EdgeS004G013082P02AtanP0_exact : (q11EdgeS004G013082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1a3c9326aec5d6e8 : q11EdgeS004G013082P02AtanP1 = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanP1_exact : (q11EdgeS004G013082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G013082P02AtanP1 = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1a3c9326aec5d6e8
  have hBridge2 : q11EdgeS004G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge10 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1125360633262830705225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P02AtanP0 * (q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1125360633262830705225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1125360633262830705225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P02AtanP0 * (q11EdgeS004G013082P02AtanDown ^ 2)) = q11EdgeS004G013082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02AtanDown ^ 2) 0 q11EdgeS004G013082P02AtanP0 q11EdgeS004G013082P02AtanP1 q11EdgeS004G013082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a8da13d1850d6b2d : q11EdgeS004G013082P02AtanP2 = N3.frac (1266436554897719346676764794459070842300625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanP2_exact : (q11EdgeS004G013082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G013082P02AtanP2 = N3.frac (1266436554897719346676764794459070842300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a8da13d1850d6b2d
  have hBridge2 : q11EdgeS004G013082P02AtanP1 = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1a3c9326aec5d6e8
  have hBridge3 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge10 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1125360633262830705225 : Int) * (1125360633262830705225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1266436554897719346676764794459070842300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P02AtanP1 * (q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (1266436554897719346676764794459070842300625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1266436554897719346676764794459070842300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1266436554897719346676764794459070842300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P02AtanP1 * (q11EdgeS004G013082P02AtanDown ^ 2)) = q11EdgeS004G013082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02AtanDown ^ 2) 1 q11EdgeS004G013082P02AtanP1 q11EdgeS004G013082P02AtanP2 q11EdgeS004G013082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e0c2779f39644cb : q11EdgeS004G013082P02AtanP3 = N3.frac (1425197843406895107078997479115755206732404288175733030208265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanP3_exact : (q11EdgeS004G013082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G013082P02AtanP3 = N3.frac (1425197843406895107078997479115755206732404288175733030208265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e0c2779f39644cb
  have hBridge2 : q11EdgeS004G013082P02AtanP2 = N3.frac (1266436554897719346676764794459070842300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a8da13d1850d6b2d
  have hBridge3 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge10 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1266436554897719346676764794459070842300625 : Int) * (1125360633262830705225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1425197843406895107078997479115755206732404288175733030208265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P02AtanP2 * (q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (1425197843406895107078997479115755206732404288175733030208265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1425197843406895107078997479115755206732404288175733030208265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1425197843406895107078997479115755206732404288175733030208265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P02AtanP2 * (q11EdgeS004G013082P02AtanDown ^ 2)) = q11EdgeS004G013082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02AtanDown ^ 2) 2 q11EdgeS004G013082P02AtanP2 q11EdgeS004G013082P02AtanP3 q11EdgeS004G013082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_025ee380403d624c : q11EdgeS004G013082P02AtanP4 = N3.frac (1603861547581204108534806741724285356943415501747300825035223966643105307842875390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanP4_exact : (q11EdgeS004G013082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G013082P02AtanP4 = N3.frac (1603861547581204108534806741724285356943415501747300825035223966643105307842875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_025ee380403d624c
  have hBridge2 : q11EdgeS004G013082P02AtanP3 = N3.frac (1425197843406895107078997479115755206732404288175733030208265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e0c2779f39644cb
  have hBridge3 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge10 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1425197843406895107078997479115755206732404288175733030208265625 : Int) * (1125360633262830705225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1603861547581204108534806741724285356943415501747300825035223966643105307842875390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P02AtanP3 * (q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (1603861547581204108534806741724285356943415501747300825035223966643105307842875390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1603861547581204108534806741724285356943415501747300825035223966643105307842875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1603861547581204108534806741724285356943415501747300825035223966643105307842875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P02AtanP3 * (q11EdgeS004G013082P02AtanDown ^ 2)) = q11EdgeS004G013082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02AtanDown ^ 2) 3 q11EdgeS004G013082P02AtanP3 q11EdgeS004G013082P02AtanP4 q11EdgeS004G013082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_876f0f652c92b71c : q11EdgeS004G013082P02AtanP5 = N3.frac (1804922646851887536116958586200379978148951367102933809247502185982488124938347358078155928034766103515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanP5_exact : (q11EdgeS004G013082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G013082P02AtanP5 = N3.frac (1804922646851887536116958586200379978148951367102933809247502185982488124938347358078155928034766103515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_876f0f652c92b71c
  have hBridge2 : q11EdgeS004G013082P02AtanP4 = N3.frac (1603861547581204108534806741724285356943415501747300825035223966643105307842875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_025ee380403d624c
  have hBridge3 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge10 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1603861547581204108534806741724285356943415501747300825035223966643105307842875390625 : Int) * (1125360633262830705225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1804922646851887536116958586200379978148951367102933809247502185982488124938347358078155928034766103515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P02AtanP4 * (q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (1804922646851887536116958586200379978148951367102933809247502185982488124938347358078155928034766103515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1804922646851887536116958586200379978148951367102933809247502185982488124938347358078155928034766103515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1804922646851887536116958586200379978148951367102933809247502185982488124938347358078155928034766103515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P02AtanP4 * (q11EdgeS004G013082P02AtanDown ^ 2)) = q11EdgeS004G013082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02AtanDown ^ 2) 4 q11EdgeS004G013082P02AtanP4 q11EdgeS004G013082P02AtanP5 q11EdgeS004G013082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2a7ed8ae0962a763 : q11EdgeS004G013082P02AtanP6 = N3.frac (2031188892851664707038046103841252560343394901589031945641762271937153189307108132238444964415604151492179198695562070556640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanP6_exact : (q11EdgeS004G013082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G013082P02AtanP6 = N3.frac (2031188892851664707038046103841252560343394901589031945641762271937153189307108132238444964415604151492179198695562070556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a7ed8ae0962a763
  have hBridge2 : q11EdgeS004G013082P02AtanP5 = N3.frac (1804922646851887536116958586200379978148951367102933809247502185982488124938347358078155928034766103515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_876f0f652c92b71c
  have hBridge3 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33546395235 : Int) * (-33546395235 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1125360633262830705225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P02AtanDown ^ 2) = (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanDown) := pow_two q11EdgeS004G013082P02AtanDown
  have hBridge10 : (q11EdgeS004G013082P02AtanDown ^ 2) = N3.frac (1125360633262830705225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1804922646851887536116958586200379978148951367102933809247502185982488124938347358078155928034766103515625 : Int) * (1125360633262830705225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2031188892851664707038046103841252560343394901589031945641762271937153189307108132238444964415604151492179198695562070556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P02AtanP5 * (q11EdgeS004G013082P02AtanDown ^ 2)) = N3.frac (2031188892851664707038046103841252560343394901589031945641762271937153189307108132238444964415604151492179198695562070556640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2031188892851664707038046103841252560343394901589031945641762271937153189307108132238444964415604151492179198695562070556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2031188892851664707038046103841252560343394901589031945641762271937153189307108132238444964415604151492179198695562070556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P02AtanP5 * (q11EdgeS004G013082P02AtanDown ^ 2)) = q11EdgeS004G013082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P02AtanDown ^ 2) 5 q11EdgeS004G013082P02AtanP5 q11EdgeS004G013082P02AtanP6 q11EdgeS004G013082P02AtanP5_exact hBridge19
def q11EdgeS004G013082P02AtanSeries : QI := ⟨((-25561111966731032063460102650289127870981756152469856739153044470615134220798254159007769656072368250244977242082402017990267269428188782232912468571352535 : Rat) / (1001 * 2 ^ 507)), ((-25561111966349567676139452941933756206698939677022794258296545506817424236219381096355630825975220715752677087618799477428838004863939833349510228142690857 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G013082P02AtanShifted : QI := ⟨((80537185129719969789795088527186056298635423606051920378735512893543867486312460792912182474951548493531500304372620652711462600995342814490218488468976219625841361698621 : Rat) / (477313995361328125 * 2 ^ 507)), ((16107437025980373236880151004326742255077337487335318186868443604621355493219465064605801540648696470467277213208082784222031334899018300986810866604334192140761312575527 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G013082P02AtanPositive : QI := ⟨((46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817 : Rat) / (95462799072265625 * 2 ^ 507)), ((233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G013082P02AtanValue : QI := ⟨((1284332591439 : Rat) / 1099511627776), ((1284332591441 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_283869fd0c5f5ee4 : q11EdgeS004G013082P02AtanSeries.lo = N3.frac (-25561111966731032063460102650289127870981756152469856739153044470615134220798254159007769656072368250244977242082402017990267269428188782232912468571352535) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4697b0809717a1fb : q11EdgeS004G013082P02AtanSeries.hi = N3.frac (-25561111966349567676139452941933756206698939677022794258296545506817424236219381096355630825975220715752677087618799477428838004863939833349510228142690857) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanSeries_exact : atser q11EdgeS004G013082P02AtanRatio = q11EdgeS004G013082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082P02AtanRatio q11EdgeS004G013082P02AtanDown q11EdgeS004G013082P02AtanUp q11EdgeS004G013082P02AtanH0 q11EdgeS004G013082P02AtanP6 q11EdgeS004G013082P02AtanSeries
    q11EdgeS004G013082P02AtanDown_exact q11EdgeS004G013082P02AtanUp_exact q11EdgeS004G013082P02AtanH0_exact q11EdgeS004G013082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P02AtanDown = N3.frac (-33546395235) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G013082P02AtanUp = N3.frac (-67092790469) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082P02AtanH0 = N3.frac (193932621979991560322443752432329164255008631682318907348314375680216336305254493190049292894391340734731723900517581473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e67186ce9f48a27e
  have hBridge7 : q11EdgeS004G013082P02AtanP6 = N3.frac (2031188892851664707038046103841252560343394901589031945641762271937153189307108132238444964415604151492179198695562070556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a7ed8ae0962a763
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-33546395235 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33546395234 rfl
  have hBridge11 : q11EdgeS004G013082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-33546395235 : Int) * (193932621979991560322443752432329164255008631682318907348314375680216336305254493190049292894391340734731723900517581473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-6505740385900645144541042160151406735715753886751613027219899857600809187999746835813009548567529031048865701659658609159571481155 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanH0) = N3.frac (-6505740385900645144541042160151406735715753886751613027219899857600809187999746835813009548567529031048865701659658609159571481155) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G013082P02AtanDown) = N3.frac (33546395235) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-33546395235) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (33546395235 : Int) * (2031188892851664707038046103841252560343394901589031945641762271937153189307108132238444964415604151492179198695562070556640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (68139065396544010489998780781610510086735212690389595189539592896315289969237025198953520038081367667263458410886921659368022860107421875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G013082P02AtanDown) * q11EdgeS004G013082P02AtanP6) = N3.frac (68139065396544010489998780781610510086735212690389595189539592896315289969237025198953520038081367667263458410886921659368022860107421875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68139065396544010489998780781610510086735212690389595189539592896315289969237025198953520038081367667263458410886921659368022860107421875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (68139065396544010489998780781610510086735212690389595189539592896315289969237025198953520038081367667263458410886921659368022860107421875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G013082P02AtanDown) * q11EdgeS004G013082P02AtanP6) / (13 : Rat)) = N3.frac (68139065396544010489998780781610510086735212690389595189539592896315289969237025198953520038081367667263458410886921659368022860107421875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-6505740385900645144541042160151406735715753886751613027219899857600809187999746835813009548567529031048865701659658609159571481155 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (68139065396544010489998780781610510086735212690389595189539592896315289969237025198953520038081367667263458410886921659368022860107421875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-25561111966731032063460102650289127870981756152469856739153044470615134220798254159007769656072368250244977242082402017990267269428188782232912468571352535 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanH0) - (((-q11EdgeS004G013082P02AtanDown) * q11EdgeS004G013082P02AtanP6) / (13 : Rat))) = N3.frac (-25561111966731032063460102650289127870981756152469856739153044470615134220798254159007769656072368250244977242082402017990267269428188782232912468571352535) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-6505740385900645144541042160151406735715753886751613027219899857600809187999746835813009548567529031048865701659658609159571481155 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (68139065396544010489998780781610510086735212690389595189539592896315289969237025198953520038081367667263458410886921659368022860107421875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-25561111966731021570044031582511512411169515784451303381930290150617475031700948126453114393570487611402891377551781259417671992842253239557392012028383785 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanH0) + (((-q11EdgeS004G013082P02AtanDown) * q11EdgeS004G013082P02AtanP6) / (13 : Rat))) = N3.frac (-25561111966731021570044031582511512411169515784451303381930290150617475031700948126453114393570487611402891377551781259417671992842253239557392012028383785) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-67092790469 : Int) * 549755813888 - (-33546395235 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G013082P02AtanUp - q11EdgeS004G013082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-25561111966731021570044031582511512411169515784451303381930290150617475031700948126453114393570487611402891377551781259417671992842253239557392012028383785 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-25561111966349567676139452941933756206698939677022794258296545506817424236219381096355630825975220715752677087618799477428838004863939833349510228142690857 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanH0) + (((-q11EdgeS004G013082P02AtanDown) * q11EdgeS004G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P02AtanUp - q11EdgeS004G013082P02AtanDown)) = N3.frac (-25561111966349567676139452941933756206698939677022794258296545506817424236219381096355630825975220715752677087618799477428838004863939833349510228142690857) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G013082P02AtanSeries.lo = N3.frac (-25561111966731032063460102650289127870981756152469856739153044470615134220798254159007769656072368250244977242082402017990267269428188782232912468571352535) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_283869fd0c5f5ee4
  have hBridge53 : q11EdgeS004G013082P02AtanSeries.hi = N3.frac (-25561111966349567676139452941933756206698939677022794258296545506817424236219381096355630825975220715752677087618799477428838004863939833349510228142690857) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4697b0809717a1fb
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-25561111966731032063460102650289127870981756152469856739153044470615134220798254159007769656072368250244977242082402017990267269428188782232912468571352535 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-25561111966731032063460102650289127870981756152469856739153044470615134220798254159007769656072368250244977242082402017990267269428188782232912468571352535 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanH0) - (((-q11EdgeS004G013082P02AtanDown) * q11EdgeS004G013082P02AtanP6) / (13 : Rat))) = q11EdgeS004G013082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-25561111966349567676139452941933756206698939677022794258296545506817424236219381096355630825975220715752677087618799477428838004863939833349510228142690857 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-25561111966349567676139452941933756206698939677022794258296545506817424236219381096355630825975220715752677087618799477428838004863939833349510228142690857 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G013082P02AtanDown * q11EdgeS004G013082P02AtanH0) + (((-q11EdgeS004G013082P02AtanDown) * q11EdgeS004G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P02AtanUp - q11EdgeS004G013082P02AtanDown)) = q11EdgeS004G013082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b26b7092f23ff589 : q11EdgeS004G013082P02AtanShifted.lo = N3.frac (80537185129719969789795088527186056298635423606051920378735512893543867486312460792912182474951548493531500304372620652711462600995342814490218488468976219625841361698621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_027f9ac9b32726f4 : q11EdgeS004G013082P02AtanShifted.hi = N3.frac (16107437025980373236880151004326742255077337487335318186868443604621355493219465064605801540648696470467277213208082784222031334899018300986810866604334192140761312575527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanShifted_exact : atanS q11EdgeS004G013082P02AtanReduced = q11EdgeS004G013082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082P02AtanReduced q11EdgeS004G013082P02AtanRatio q11EdgeS004G013082P02AtanIndex q11EdgeS004G013082P02AtanSeries q11EdgeS004G013082P02AtanShifted
    q11EdgeS004G013082P02AtanIndex_exact q11EdgeS004G013082P02AtanRatio_exact q11EdgeS004G013082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082P02AtanSeries.lo = N3.frac (-25561111966731032063460102650289127870981756152469856739153044470615134220798254159007769656072368250244977242082402017990267269428188782232912468571352535) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_283869fd0c5f5ee4
  have hBridge9 : q11EdgeS004G013082P02AtanSeries.hi = N3.frac (-25561111966349567676139452941933756206698939677022794258296545506817424236219381096355630825975220715752677087618799477428838004863939833349510228142690857) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4697b0809717a1fb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-25561111966731032063460102650289127870981756152469856739153044470615134220798254159007769656072368250244977242082402017990267269428188782232912468571352535 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (80537185129719969789795088527186056298635423606051920378735512893543867486312460792912182474951548493531500304372620652711462600995342814490218488468976219625841361698621 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G013082P02AtanSeries.lo) = N3.frac (80537185129719969789795088527186056298635423606051920378735512893543867486312460792912182474951548493531500304372620652711462600995342814490218488468976219625841361698621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-25561111966349567676139452941933756206698939677022794258296545506817424236219381096355630825975220715752677087618799477428838004863939833349510228142690857 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (16107437025980373236880151004326742255077337487335318186868443604621355493219465064605801540648696470467277213208082784222031334899018300986810866604334192140761312575527 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G013082P02AtanSeries.hi) = N3.frac (16107437025980373236880151004326742255077337487335318186868443604621355493219465064605801540648696470467277213208082784222031334899018300986810866604334192140761312575527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082P02AtanShifted.lo = N3.frac (80537185129719969789795088527186056298635423606051920378735512893543867486312460792912182474951548493531500304372620652711462600995342814490218488468976219625841361698621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b26b7092f23ff589
  have hBridge21 : q11EdgeS004G013082P02AtanShifted.hi = N3.frac (16107437025980373236880151004326742255077337487335318186868443604621355493219465064605801540648696470467277213208082784222031334899018300986810866604334192140761312575527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_027f9ac9b32726f4
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (80537185129719969789795088527186056298635423606051920378735512893543867486312460792912182474951548493531500304372620652711462600995342814490218488468976219625841361698621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (80537185129719969789795088527186056298635423606051920378735512893543867486312460792912182474951548493531500304372620652711462600995342814490218488468976219625841361698621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G013082P02AtanSeries.lo) = q11EdgeS004G013082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (16107437025980373236880151004326742255077337487335318186868443604621355493219465064605801540648696470467277213208082784222031334899018300986810866604334192140761312575527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (16107437025980373236880151004326742255077337487335318186868443604621355493219465064605801540648696470467277213208082784222031334899018300986810866604334192140761312575527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G013082P02AtanSeries.hi) = q11EdgeS004G013082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_391d77b82152e61c : q11EdgeS004G013082P02AtanPositive.lo = N3.frac (46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22da4d95fcf09f32 : q11EdgeS004G013082P02AtanPositive.hi = N3.frac (233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P02AtanPositive_exact : atanP q11EdgeS004G013082P02AtanMagnitude = q11EdgeS004G013082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082P02AtanMagnitude q11EdgeS004G013082P02AtanReduced q11EdgeS004G013082P02AtanShifted q11EdgeS004G013082P02AtanPositive
    q11EdgeS004G013082P02AtanReduced_exact q11EdgeS004G013082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P02AtanMagnitude = N3.frac (9154867564496898014549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (9154867564496898014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5255053108446898014548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082P02AtanShifted.lo = N3.frac (80537185129719969789795088527186056298635423606051920378735512893543867486312460792912182474951548493531500304372620652711462600995342814490218488468976219625841361698621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b26b7092f23ff589
  have hBridge24 : q11EdgeS004G013082P02AtanShifted.hi = N3.frac (16107437025980373236880151004326742255077337487335318186868443604621355493219465064605801540648696470467277213208082784222031334899018300986810866604334192140761312575527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_027f9ac9b32726f4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (16107437025980373236880151004326742255077337487335318186868443604621355493219465064605801540648696470467277213208082784222031334899018300986810866604334192140761312575527 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P02AtanShifted.hi) = N3.frac (46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (80537185129719969789795088527186056298635423606051920378735512893543867486312460792912182474951548493531500304372620652711462600995342814490218488468976219625841361698621 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P02AtanShifted.lo) = N3.frac (233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082P02AtanPositive.lo = N3.frac (46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_391d77b82152e61c
  have hBridge46 : q11EdgeS004G013082P02AtanPositive.hi = N3.frac (233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22da4d95fcf09f32
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P02AtanShifted.hi) = q11EdgeS004G013082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P02AtanShifted.lo) = q11EdgeS004G013082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082P02AtanValue_exact : atanI q11EdgeS004G013082P02AtanArgument = q11EdgeS004G013082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082P02AtanArgument q11EdgeS004G013082P02AtanMagnitude q11EdgeS004G013082P02AtanPositive q11EdgeS004G013082P02AtanValue
    q11EdgeS004G013082P02AtanMagnitude_exact q11EdgeS004G013082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P02AtanArgument = N3.frac (9154867564496898014549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (9154867564496898014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9154867564496898014549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P02AtanPositive.lo = N3.frac (46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_391d77b82152e61c
  have hBridge10 : q11EdgeS004G013082P02AtanPositive.hi = N3.frac (233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22da4d95fcf09f32
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1284332591439 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38540096966262435272486848020875414779096219869790254460897140255686581948423871703399233322857957769710539553182525956757618397335499928404002783537314839329442986196992 rfl
  have hInt13 : (46721808249791374077499646705811599913242521491429673560874021474243165866873584123243064419908723645327744558704496139416828299052077877960410737070294020054021998329817 : Int) * 1099511627776 < ((1284332591439 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1458242859226309989759280965018466463199418412547487900831066036601381066726021234078224714473952158366090949889832821077177425448085013568431983515485160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS004G013082P02AtanPositive.lo) = N3.frac (1284332591439) 1099511627776 := root129_rdn_cert (1284332591439 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1284332591441 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192705987722796436241246836640218430340243527114001998432560595454222016085922372287144474961068285049589067866617994833426554852811317879661555125312801841973199995142143 rfl
  have hInt17 : (233609041249138766783103858519142873174520024512420385391034203457837182873195990303639346403214299408880545006123571713684751331336947049691759425473754464897386062004419 : Int) * 1099511627776 ≤ (1284332591441 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7285711404647290069983808289250975871234664297686713376080436007217798989827092400242815225591264590794084648743799055747424261106606830200618709951198158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS004G013082P02AtanPositive.hi) = N3.frac (1284332591441) 1099511627776 := root129_rup_cert (1284332591441 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082P02AtanValue.lo = N3.frac (1284332591439) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082P02AtanValue.hi = N3.frac (1284332591441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284332591439 : Int) * 1099511627776 = (1284332591439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082P02AtanPositive.lo) = q11EdgeS004G013082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1284332591441 : Int) * 1099511627776 = (1284332591441 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082P02AtanPositive.hi) = q11EdgeS004G013082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082P02 : EV := ⟨⟨((137198447281 : Rat) / 1099511627776), ((17149805911 : Rat) / 137438953472)⟩, ⟨((636032721861 : Rat) / 1099511627776), ((1272065443727 : Rat) / 2199023255552)⟩, ⟨((1284332591439 : Rat) / 1099511627776), ((1284332591441 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082P02AtU_exact : edge q11EdgeS004G013082P02U q11EdgeS004G013082Y = q11EdgeS004G013082P02 := by
  refine q11Edge082_exact q11EdgeS004G013082P02U q11EdgeS004G013082Y q11EdgeS004G013082P02LogArgument q11EdgeS004G013082P02AtanArgument q11EdgeS004G013082P02LogValue q11EdgeS004G013082P02AtanValue q11EdgeS004G013082P02
    q11EdgeS004G013082P02LogArgument_exact q11EdgeS004G013082P02AtanArgument_exact q11EdgeS004G013082P02LogValue_exact q11EdgeS004G013082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P02U = N3.frac (9154867564496898014549) (5580025277611661005000) := rfl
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
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (9154867564496898014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9154867564496898014549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082P02LogValue.lo = N3.frac (636032721861) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G013082P02LogValue.hi = N3.frac (1272065443727) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (636032721861 : Int) * (1099511627776 : Int) = (636032721861 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.lo) = N3.frac (636032721861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1272065443727 : Int) * (2199023255552 : Int) = (1272065443727 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.hi) = N3.frac (1272065443727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082P02AtanValue.lo = N3.frac (1284332591439) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082P02AtanValue.hi = N3.frac (1284332591441) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((636032721861 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-463478905915 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.lo) - (1 : Rat)) = N3.frac (-463478905915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1227060535203604736241330814976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9154867564496898014549 : Int) * (-463478905915 : Int) * (1227060535203604736241330814976000 : Int) = (-848617600517948597838901254431467 : Int) * 5580025277611661005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.lo) - (1 : Rat))) = N3.frac (-848617600517948597838901254431467) (1227060535203604736241330814976000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (1284332591439 : Int) * (9586410431278162001885396992 : Int) = (7826029385109329174618671875 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082P02AtanValue.lo) = N3.frac (7826029385109329174618671875) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1227060535203604736241330814976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1227060535203604736241330814976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-848617600517948597838901254431467 : Int) * 9586410431278162001885396992 + (7826029385109329174618671875 : Int) * 1227060535203604736241330814976000) * (1227060535203604736241330814976000 : Int) = (153114160776045536512288745568533 : Int) * 1227060535203604736241330814976000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P02AtanValue.lo)) = N3.frac (153114160776045536512288745568533) (1227060535203604736241330814976000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1272065443727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-926957811825 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.hi) - (1 : Rat)) = N3.frac (-926957811825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (490824214081441894496532325990400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9154867564496898014549 : Int) * (-926957811825 : Int) * (490824214081441894496532325990400 : Int) = (-339447040205348465622661122169677 : Int) * 5580025277611661005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.hi) - (1 : Rat))) = N3.frac (-339447040205348465622661122169677) (490824214081441894496532325990400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (1284332591441 : Int) * (9586410431278162001885396992 : Int) = (7826029385121516094793828125 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082P02AtanValue.hi) = N3.frac (7826029385121516094793828125) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (490824214081441894496532325990400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (490824214081441894496532325990400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-339447040205348465622661122169677 : Int) * 9586410431278162001885396992 + (7826029385121516094793828125 : Int) * 490824214081441894496532325990400) * (490824214081441894496532325990400 : Int) = (61245664312873158430782877830323 : Int) * 490824214081441894496532325990400 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P02AtanValue.hi)) = N3.frac (61245664312873158430782877830323) (490824214081441894496532325990400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1227060535203604736241330814976000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (137198447281 : Int) * 1227060535203604736241330814976000 ≤ (153114160776045536512288745568533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 698590232557704555617324114116608 rfl
  have hInt80 : (153114160776045536512288745568533 : Int) * 1099511627776 < ((137198447281 : Int)+1) * 1227060535203604736241330814976000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528470302645900180624006700859391 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P02AtanValue.lo))) = N3.frac (137198447281) 1099511627776 := root129_rdn_cert (137198447281 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (490824214081441894496532325990400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((137198447288 : Int)-1) * 490824214081441894496532325990400 < (61245664312873158430782877830323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33730090612514097562790393806847 rfl
  have hInt84 : (61245664312873158430782877830323 : Int) * 1099511627776 ≤ (137198447288 : Int) * 490824214081441894496532325990400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457094123468927796933741932183552 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P02AtanValue.hi))) = N3.frac (137198447288) 1099511627776 := root129_rup_cert (137198447288 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082P02.g.lo = N3.frac (137198447281) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (137198447281 : Int) * 1099511627776 = (137198447281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P02AtanValue.lo))) = q11EdgeS004G013082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082P02.g.hi = N3.frac (17149805911) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (137198447288 : Int) * 137438953472 = (17149805911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P02AtanValue.hi))) = q11EdgeS004G013082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082P02.l.lo = N3.frac (636032721861) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (636032721861 : Int) * 1099511627776 = (636032721861 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.lo) = q11EdgeS004G013082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082P02.l.hi = N3.frac (1272065443727) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1272065443727 : Int) * 2199023255552 = (1272065443727 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P02LogValue.hi) = q11EdgeS004G013082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082P02.a.lo = N3.frac (1284332591439) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1284332591439 : Int) * 1099511627776 = (1284332591439 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082P02AtanValue.lo = q11EdgeS004G013082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082P02.a.hi = N3.frac (1284332591441) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1284332591441 : Int) * 1099511627776 = (1284332591441 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082P02AtanValue.hi = q11EdgeS004G013082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082P02_exact : edge (q11EdgeS004G013082X - pinnedEdge 2) q11EdgeS004G013082Y = q11EdgeS004G013082P02 := by
  rw [q11EdgeS004G013082P02U_exact]
  exact q11EdgeS004G013082P02AtU_exact

end Li2Lean.P0.Q11Data
end
