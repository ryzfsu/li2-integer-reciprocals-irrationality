/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G005.Coordinates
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
def q11EdgeS004G005082P05U : Rat := ((144714843953706941917 : Rat) / 108218060911327602500)
def q11EdgeS004G005082P05LogArgument : Rat := ((25252019383055058671639479122676011634889 : Rat) / 11711148707407811164520299078398006250000)
def q11EdgeS004G005082P05AtanArgument : Rat := ((144714843953706941917 : Rat) / 65647797545000000000)
theorem q11EdgeS004G005082P05U_exact : q11EdgeS004G005082X - pinnedEdge 5 = q11EdgeS004G005082P05U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 32 - (28 : Int) * 216436121822655205000) * (108218060911327602500 : Int) = (144714843953706941917 : Int) * 216436121822655205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G005082X - pinnedEdge 5) = N3.frac (144714843953706941917) (108218060911327602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082P05U = N3.frac (144714843953706941917) (108218060911327602500) := rfl
  have hInt9 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144714843953706941917 : Int) * 108218060911327602500 = (144714843953706941917 : Int) * 108218060911327602500 := rfl
  have hBridge12 : (q11EdgeS004G005082X - pinnedEdge 5) = q11EdgeS004G005082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082P05LogArgument_exact : q11EdgeS004G005082P05U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082P05LogArgument := by
  have hBridge1 : q11EdgeS004G005082P05U = N3.frac (144714843953706941917) (108218060911327602500) := rfl
  have hInt2 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144714843953706941917 : Int) * (144714843953706941917 : Int) * (11711148707407811164520299078398006250000 : Int) = (20942386060545750644614479122676011634889 : Int) * 108218060911327602500 * 108218060911327602500 := rfl
  have hBridge6 : (q11EdgeS004G005082P05U * q11EdgeS004G005082P05U) = N3.frac (20942386060545750644614479122676011634889) (11711148707407811164520299078398006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05U ^ 2) = (q11EdgeS004G005082P05U * q11EdgeS004G005082P05U) := pow_two q11EdgeS004G005082P05U
  have hBridge8 : (q11EdgeS004G005082P05U ^ 2) = N3.frac (20942386060545750644614479122676011634889) (11711148707407811164520299078398006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt10 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26259119018000000 : Int) * (26259119018000000 : Int) * (1873783793185249786323247852543681 : Int) = (689541331601489284324000000000000 : Int) * 43287224364531041 * 43287224364531041 := rfl
  have hBridge14 : (q11EdgeS004G005082Y * q11EdgeS004G005082Y) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G005082Y ^ 2) = (q11EdgeS004G005082Y * q11EdgeS004G005082Y) := pow_two q11EdgeS004G005082Y
  have hBridge16 : (q11EdgeS004G005082Y ^ 2) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := hBridge15.trans hBridge14
  have hInt17 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((20942386060545750644614479122676011634889 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 11711148707407811164520299078398006250000) * (11711148707407811164520299078398006250000 : Int) = (25252019383055058671639479122676011634889 : Int) * 11711148707407811164520299078398006250000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082P05U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (25252019383055058671639479122676011634889) (11711148707407811164520299078398006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082P05LogArgument = N3.frac (25252019383055058671639479122676011634889) (11711148707407811164520299078398006250000) := rfl
  have hInt23 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25252019383055058671639479122676011634889 : Int) * 11711148707407811164520299078398006250000 = (25252019383055058671639479122676011634889 : Int) * 11711148707407811164520299078398006250000 := rfl
  have hBridge26 : ((q11EdgeS004G005082P05U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082P05AtanArgument_exact : q11EdgeS004G005082P05U / q11EdgeS004G005082Y = q11EdgeS004G005082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G005082P05U = N3.frac (144714843953706941917) (108218060911327602500) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144714843953706941917 : Int) * 43287224364531041 * (65647797545000000000 : Int) = (144714843953706941917 : Int) * 108218060911327602500 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082P05U / q11EdgeS004G005082Y) = N3.frac (144714843953706941917) (65647797545000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082P05AtanArgument = N3.frac (144714843953706941917) (65647797545000000000) := rfl
  have hInt10 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (144714843953706941917 : Int) * 65647797545000000000 = (144714843953706941917 : Int) * 65647797545000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082P05U / q11EdgeS004G005082Y) = q11EdgeS004G005082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082P05LogK : Int := 1
def q11EdgeS004G005082P05LogDown : Rat := ((1185404166157 : Rat) / 1099511627776)
def q11EdgeS004G005082P05LogUp : Rat := ((592702083079 : Rat) / 549755813888)
def q11EdgeS004G005082P05LogY : Rat := ((85892538381 : Rat) / 2284915793933)
theorem q11EdgeS004G005082P05LogK_exact : logRed q11EdgeS004G005082P05LogArgument = q11EdgeS004G005082P05LogK := by
  have hBridge1 : q11EdgeS004G005082P05LogArgument = N3.frac (25252019383055058671639479122676011634889) (11711148707407811164520299078398006250000) := rfl
  have hInt2 : (11711148707407811164520299078398006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4002144913904378096126976666701602824009 : Int) * 25252019383055058671639479122676011634889 + (-8629575412681960872676138724628413171429 : Int) * 11711148707407811164520299078398006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082P05LogArgument.num = (25252019383055058671639479122676011634889 : Int) ∧ q11EdgeS004G005082P05LogArgument.den = (11711148707407811164520299078398006250000 : Nat) := N3.canonical hInt2 (4002144913904378096126976666701602824009) (-8629575412681960872676138724628413171429) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 25252019383055058671639479122676011634889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25252019383055058671639479122676011634889 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25252019383055058671639479122676011634889 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11711148707407811164520299078398006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (11711148707407811164520299078398006250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 11711148707407811164520299078398006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23422297414815622329040598156796012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25252019383055058671639479122676011634889 : Int) * 1 * (23422297414815622329040598156796012500000 : Int) = (25252019383055058671639479122676011634889 : Int) * 11711148707407811164520299078398006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082P05LogArgument / pow2z (1 : Int)) = N3.frac (25252019383055058671639479122676011634889) (23422297414815622329040598156796012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (23422297414815622329040598156796012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23422297414815622329040598156796012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25252019383055058671639479122676011634889 : Int) * 3 ≤ (4 : Int) * 23422297414815622329040598156796012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17933131510097313301243955259156015095333 rfl
  have hBridge42 : (q11EdgeS004G005082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (23422297414815622329040598156796012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23422297414815622329040598156796012499999 rfl
  have hInt45 : (2 : Int) * 23422297414815622329040598156796012500000 ≤ (25252019383055058671639479122676011634889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28911463319533931356837241054436009904667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G005082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G005082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25252019383055058671639479122676011634889 : Int) - (Nat.log2 11711148707407811164520299078398006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G005082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G005082P05LogDown_exact : rdn (q11EdgeS004G005082P05LogArgument / pow2z q11EdgeS004G005082P05LogK) = q11EdgeS004G005082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P05LogArgument = N3.frac (25252019383055058671639479122676011634889) (11711148707407811164520299078398006250000) := rfl
  have hInt10 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23422297414815622329040598156796012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25252019383055058671639479122676011634889 : Int) * 1 * (23422297414815622329040598156796012500000 : Int) = (25252019383055058671639479122676011634889 : Int) * 11711148707407811164520299078398006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P05LogArgument / pow2z q11EdgeS004G005082P05LogK) = N3.frac (25252019383055058671639479122676011634889) (23422297414815622329040598156796012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (23422297414815622329040598156796012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1185404166157 : Int) * 23422297414815622329040598156796012500000 ≤ (25252019383055058671639479122676011634889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3201307032107432940981605439270420576864 rfl
  have hInt18 : (25252019383055058671639479122676011634889 : Int) * 1099511627776 < ((1185404166157 : Int)+1) * 23422297414815622329040598156796012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20220990382708189388058992717525591923135 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082P05LogArgument / pow2z q11EdgeS004G005082P05LogK)) = N3.frac (1185404166157) 1099511627776 := root129_rdn_cert (1185404166157 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P05LogDown = N3.frac (1185404166157) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1185404166157 : Int) * 1099511627776 = (1185404166157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082P05LogArgument / pow2z q11EdgeS004G005082P05LogK)) = q11EdgeS004G005082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P05LogUp_exact : rup (q11EdgeS004G005082P05LogArgument / pow2z q11EdgeS004G005082P05LogK) = q11EdgeS004G005082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P05LogArgument = N3.frac (25252019383055058671639479122676011634889) (11711148707407811164520299078398006250000) := rfl
  have hInt10 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23422297414815622329040598156796012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25252019383055058671639479122676011634889 : Int) * 1 * (23422297414815622329040598156796012500000 : Int) = (25252019383055058671639479122676011634889 : Int) * 11711148707407811164520299078398006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P05LogArgument / pow2z q11EdgeS004G005082P05LogK) = N3.frac (25252019383055058671639479122676011634889) (23422297414815622329040598156796012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (23422297414815622329040598156796012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1185404166158 : Int)-1) * 23422297414815622329040598156796012500000 < (25252019383055058671639479122676011634889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3201307032107432940981605439270420576863 rfl
  have hInt18 : (25252019383055058671639479122676011634889 : Int) * 1099511627776 ≤ (1185404166158 : Int) * 23422297414815622329040598156796012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20220990382708189388058992717525591923136 rfl
  have hBridge19 : (rup (q11EdgeS004G005082P05LogArgument / pow2z q11EdgeS004G005082P05LogK)) = N3.frac (1185404166158) 1099511627776 := root129_rup_cert (1185404166158 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P05LogUp = N3.frac (592702083079) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1185404166158 : Int) * 549755813888 = (592702083079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082P05LogArgument / pow2z q11EdgeS004G005082P05LogK)) = q11EdgeS004G005082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P05LogY_exact : logCoordinate q11EdgeS004G005082P05LogDown = q11EdgeS004G005082P05LogY := by
  have hBridge1 : q11EdgeS004G005082P05LogDown = N3.frac (1185404166157) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1185404166157 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (85892538381 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082P05LogDown - (1 : Rat)) = N3.frac (85892538381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1185404166157 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2284915793933 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082P05LogDown + (1 : Rat)) = N3.frac (2284915793933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85892538381 : Int) * 1099511627776 * (2284915793933 : Int) = (85892538381 : Int) * 1099511627776 * (2284915793933 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082P05LogDown - (1 : Rat)) / (q11EdgeS004G005082P05LogDown + (1 : Rat))) = N3.frac (85892538381) (2284915793933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082P05LogDown = ((q11EdgeS004G005082P05LogDown - (1 : Rat)) / (q11EdgeS004G005082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082P05LogDown = N3.frac (85892538381) (2284915793933) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt23 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85892538381 : Int) * 2284915793933 = (85892538381 : Int) * 2284915793933 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082P05LogDown = q11EdgeS004G005082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082P05LogH0 : Rat := ((1494057862199763548541920650190110717176129996854044235354334315531760921728000153751170178289358459960945120314309285709913708 : Rat) / 1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865)
def q11EdgeS004G005082P05LogH1 : Rat := ((286279836951168357246607480516311488344577450784915954801237753399290350879658693928088890309363012289 : Rat) / 858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355)
def q11EdgeS004G005082P05LogH2 : Rat := ((10968583343855131612941855681110313840117393438563473285527694156084473973088 : Rat) / 54787555967691533513768114190134260160312828067365427396015737440588074155065)
def q11EdgeS004G005082P05LogH3 : Rat := ((300158809086426732255608844001717413624205725151015 : Rat) / 2098802262565972919739548634951258024926188946460317)
def q11EdgeS004G005082P05LogH4 : Rat := ((57495639792354972938603828 : Rat) / 516863178351082700241240411)
def q11EdgeS004G005082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P05LogP1 : Rat := ((7377528149531558101161 : Rat) / 5220840185364471719608489)
def q11EdgeS004G005082P05LogP2 : Rat := ((54427921597130535909571088176887887909547921 : Rat) / 27257172241116531425188943311055299025015440863121)
def q11EdgeS004G005082P05LogP3 : Rat := ((401543523703327168954626511635893415907097576025507331608695236281 : Rat) / 142305340175822164970826270623725351065747605369780330898742175170358634169)
def q11EdgeS004G005082P05LogP4 : Rat := ((2962398649383388626912473578002942812509501511989206700843891073316885569143274595422241 : Rat) / 742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641)
def q11EdgeS004G005082P05LogP5 : Rat := ((21855179425960218089001377842952775321394904634546056880638869637912462198585436068936291335658165928987321801 : Rat) / 3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449)
def q11EdgeS004G005082P05LogP6 : Rat := ((161237201428084467981983019852684017716176106201769829479228374495912923837260646602235659513515861902280652822395242693182418710961 : Rat) / 20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561)
theorem q11EdgeS004G005082P05LogH6_exact : hsum (q11EdgeS004G005082P05LogY ^ 2) 6 0 = q11EdgeS004G005082P05LogH6 := by
  have hBridge1 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt2 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge6 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge8 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082P05LogH5_exact : hsum (q11EdgeS004G005082P05LogY ^ 2) 5 1 = q11EdgeS004G005082P05LogH5 := by
  have hBridge1 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt2 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge6 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge8 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377528149531558101161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5220840185364471719608489 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH6)) = q11EdgeS004G005082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 5 0 q11EdgeS004G005082P05LogH6 q11EdgeS004G005082P05LogH5 q11EdgeS004G005082P05LogH6_exact hBridge32
theorem q11EdgeS004G005082P05LogH4_exact : hsum (q11EdgeS004G005082P05LogY ^ 2) 4 2 = q11EdgeS004G005082P05LogH4 := by
  have hBridge1 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt2 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge6 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge8 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P05LogH4 = N3.frac (57495639792354972938603828) (516863178351082700241240411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57429242039009188915693379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377528149531558101161 : Int) * (1 : Int) * (57429242039009188915693379 : Int) = (7377528149531558101161 : Int) * 5220840185364471719608489 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH5) = N3.frac (7377528149531558101161) (57429242039009188915693379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57429242039009188915693379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (516863178351082700241240411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57429242039009188915693379 + (7377528149531558101161 : Int) * 9) * (516863178351082700241240411 : Int) = (57495639792354972938603828 : Int) * 9 * 57429242039009188915693379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH5)) = N3.frac (57495639792354972938603828) (516863178351082700241240411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (516863178351082700241240411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516863178351082700241240411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57495639792354972938603828 : Int) * 516863178351082700241240411 = (57495639792354972938603828 : Int) * 516863178351082700241240411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH5)) = q11EdgeS004G005082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 4 1 q11EdgeS004G005082P05LogH5 q11EdgeS004G005082P05LogH4 q11EdgeS004G005082P05LogH5_exact hBridge32
theorem q11EdgeS004G005082P05LogH3_exact : hsum (q11EdgeS004G005082P05LogY ^ 2) 3 3 = q11EdgeS004G005082P05LogH3 := by
  have hBridge1 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt2 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge6 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge8 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P05LogH3 = N3.frac (300158809086426732255608844001717413624205725151015) (2098802262565972919739548634951258024926188946460317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P05LogH4 = N3.frac (57495639792354972938603828) (516863178351082700241240411) := rfl
  have hInt19 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (516863178351082700241240411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299828894652281845677078376421608289275169849494331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377528149531558101161 : Int) * (57495639792354972938603828 : Int) * (299828894652281845677078376421608289275169849494331 : Int) = (47130633449269511218638225729874907005125093812 : Int) * 5220840185364471719608489 * 516863178351082700241240411 := rfl
  have hBridge23 : ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH4) = N3.frac (47130633449269511218638225729874907005125093812) (299828894652281845677078376421608289275169849494331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299828894652281845677078376421608289275169849494331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2098802262565972919739548634951258024926188946460317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 299828894652281845677078376421608289275169849494331 + (47130633449269511218638225729874907005125093812 : Int) * 7) * (2098802262565972919739548634951258024926188946460317 : Int) = (300158809086426732255608844001717413624205725151015 : Int) * 7 * 299828894652281845677078376421608289275169849494331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH4)) = N3.frac (300158809086426732255608844001717413624205725151015) (2098802262565972919739548634951258024926188946460317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2098802262565972919739548634951258024926188946460317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2098802262565972919739548634951258024926188946460317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300158809086426732255608844001717413624205725151015 : Int) * 2098802262565972919739548634951258024926188946460317 = (300158809086426732255608844001717413624205725151015 : Int) * 2098802262565972919739548634951258024926188946460317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH4)) = q11EdgeS004G005082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 3 2 q11EdgeS004G005082P05LogH4 q11EdgeS004G005082P05LogH3 q11EdgeS004G005082P05LogH4_exact hBridge32
theorem q11EdgeS004G005082P05LogH2_exact : hsum (q11EdgeS004G005082P05LogY ^ 2) 2 4 = q11EdgeS004G005082P05LogH2 := by
  have hBridge1 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt2 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge6 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge8 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P05LogH2 = N3.frac (10968583343855131612941855681110313840117393438563473285527694156084473973088) (54787555967691533513768114190134260160312828067365427396015737440588074155065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P05LogH3 = N3.frac (300158809086426732255608844001717413624205725151015) (2098802262565972919739548634951258024926188946460317) := rfl
  have hInt19 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2098802262565972919739548634951258024926188946460317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10957511193538306702753622838026852032062565613473085479203147488117614831013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377528149531558101161 : Int) * (300158809086426732255608844001717413624205725151015 : Int) * (10957511193538306702753622838026852032062565613473085479203147488117614831013 : Int) = (2214430063364982037646568616692361610965565018077561264909333593371828415 : Int) * 5220840185364471719608489 * 2098802262565972919739548634951258024926188946460317 := rfl
  have hBridge23 : ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH3) = N3.frac (2214430063364982037646568616692361610965565018077561264909333593371828415) (10957511193538306702753622838026852032062565613473085479203147488117614831013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10957511193538306702753622838026852032062565613473085479203147488117614831013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54787555967691533513768114190134260160312828067365427396015737440588074155065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10957511193538306702753622838026852032062565613473085479203147488117614831013 + (2214430063364982037646568616692361610965565018077561264909333593371828415 : Int) * 5) * (54787555967691533513768114190134260160312828067365427396015737440588074155065 : Int) = (10968583343855131612941855681110313840117393438563473285527694156084473973088 : Int) * 5 * 10957511193538306702753622838026852032062565613473085479203147488117614831013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH3)) = N3.frac (10968583343855131612941855681110313840117393438563473285527694156084473973088) (54787555967691533513768114190134260160312828067365427396015737440588074155065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54787555967691533513768114190134260160312828067365427396015737440588074155065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54787555967691533513768114190134260160312828067365427396015737440588074155065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10968583343855131612941855681110313840117393438563473285527694156084473973088 : Int) * 54787555967691533513768114190134260160312828067365427396015737440588074155065 = (10968583343855131612941855681110313840117393438563473285527694156084473973088 : Int) * 54787555967691533513768114190134260160312828067365427396015737440588074155065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH3)) = q11EdgeS004G005082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 2 3 q11EdgeS004G005082P05LogH3 q11EdgeS004G005082P05LogH2 q11EdgeS004G005082P05LogH3_exact hBridge32
theorem q11EdgeS004G005082P05LogH1_exact : hsum (q11EdgeS004G005082P05LogY ^ 2) 1 5 = q11EdgeS004G005082P05LogH1 := by
  have hBridge1 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt2 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge6 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge8 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P05LogH1 = N3.frac (286279836951168357246607480516311488344577450784915954801237753399290350879658693928088890309363012289) (858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P05LogH2 = N3.frac (10968583343855131612941855681110313840117393438563473285527694156084473973088) (54787555967691533513768114190134260160312828067365427396015737440588074155065) := rfl
  have hInt19 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54787555967691533513768114190134260160312828067365427396015737440588074155065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286037073854029034589645688160255504272731527621960348282971588484309938707321289104707009761276346785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377528149531558101161 : Int) * (10968583343855131612941855681110313840117393438563473285527694156084473973088 : Int) * (286037073854029034589645688160255504272731527621960348282971588484309938707321289104707009761276346785 : Int) = (80921032379774218987264118685328023948641054318535506088721638326804057445801607793960182695555168 : Int) * 5220840185364471719608489 * 54787555967691533513768114190134260160312828067365427396015737440588074155065 := rfl
  have hBridge23 : ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH2) = N3.frac (80921032379774218987264118685328023948641054318535506088721638326804057445801607793960182695555168) (286037073854029034589645688160255504272731527621960348282971588484309938707321289104707009761276346785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286037073854029034589645688160255504272731527621960348282971588484309938707321289104707009761276346785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286037073854029034589645688160255504272731527621960348282971588484309938707321289104707009761276346785 + (80921032379774218987264118685328023948641054318535506088721638326804057445801607793960182695555168 : Int) * 3) * (858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355 : Int) = (286279836951168357246607480516311488344577450784915954801237753399290350879658693928088890309363012289 : Int) * 3 * 286037073854029034589645688160255504272731527621960348282971588484309938707321289104707009761276346785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH2)) = N3.frac (286279836951168357246607480516311488344577450784915954801237753399290350879658693928088890309363012289) (858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (286279836951168357246607480516311488344577450784915954801237753399290350879658693928088890309363012289 : Int) * 858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355 = (286279836951168357246607480516311488344577450784915954801237753399290350879658693928088890309363012289 : Int) * 858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH2)) = q11EdgeS004G005082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 1 4 q11EdgeS004G005082P05LogH2 q11EdgeS004G005082P05LogH1 q11EdgeS004G005082P05LogH2_exact hBridge32
theorem q11EdgeS004G005082P05LogH0_exact : hsum (q11EdgeS004G005082P05LogY ^ 2) 0 6 = q11EdgeS004G005082P05LogH0 := by
  have hBridge1 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt2 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge6 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge8 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P05LogH0 = N3.frac (1494057862199763548541920650190110717176129996854044235354334315531760921728000153751170178289358459960945120314309285709913708) (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P05LogH1 = N3.frac (286279836951168357246607480516311488344577450784915954801237753399290350879658693928088890309363012289) (858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355) := rfl
  have hInt19 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7377528149531558101161 : Int) * (286279836951168357246607480516311488344577450784915954801237753399290350879658693928088890309363012289 : Int) * (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 : Int) = (704012518583516420185126185907163808488851464436144324718490359899968080536067092641850657131893050745331679910929316055843 : Int) * 5220840185364471719608489 * 858111221562087103768937064480766512818194582865881044848914765452929816121963867314121029283829040355 := rfl
  have hBridge23 : ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH1) = N3.frac (704012518583516420185126185907163808488851464436144324718490359899968080536067092641850657131893050745331679910929316055843) (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 + (704012518583516420185126185907163808488851464436144324718490359899968080536067092641850657131893050745331679910929316055843 : Int) * 1) * (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 : Int) = (1494057862199763548541920650190110717176129996854044235354334315531760921728000153751170178289358459960945120314309285709913708 : Int) * 1 * 1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH1)) = N3.frac (1494057862199763548541920650190110717176129996854044235354334315531760921728000153751170178289358459960945120314309285709913708) (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1494057862199763548541920650190110717176129996854044235354334315531760921728000153751170178289358459960945120314309285709913708 : Int) * 1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 = (1494057862199763548541920650190110717176129996854044235354334315531760921728000153751170178289358459960945120314309285709913708 : Int) * 1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P05LogY ^ 2) * q11EdgeS004G005082P05LogH1)) = q11EdgeS004G005082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 0 5 q11EdgeS004G005082P05LogH1 q11EdgeS004G005082P05LogH0 q11EdgeS004G005082P05LogH1_exact hBridge32
theorem q11EdgeS004G005082P05LogP0_exact : (q11EdgeS004G005082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P05LogP0 := by
  have hBridge1 : q11EdgeS004G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082P05LogP1_exact : (q11EdgeS004G005082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P05LogP1 := by
  have hBridge1 : q11EdgeS004G005082P05LogP1 = N3.frac (7377528149531558101161) (5220840185364471719608489) := rfl
  have hBridge2 : q11EdgeS004G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt4 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge8 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge10 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7377528149531558101161 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 1 * 5220840185364471719608489 := rfl
  have hBridge15 : (q11EdgeS004G005082P05LogP0 * (q11EdgeS004G005082P05LogY ^ 2)) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7377528149531558101161 : Int) * 5220840185364471719608489 = (7377528149531558101161 : Int) * 5220840185364471719608489 := rfl
  have hBridge19 : (q11EdgeS004G005082P05LogP0 * (q11EdgeS004G005082P05LogY ^ 2)) = q11EdgeS004G005082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 0 q11EdgeS004G005082P05LogP0 q11EdgeS004G005082P05LogP1 q11EdgeS004G005082P05LogP0_exact hBridge19
theorem q11EdgeS004G005082P05LogP2_exact : (q11EdgeS004G005082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P05LogP2 := by
  have hBridge1 : q11EdgeS004G005082P05LogP2 = N3.frac (54427921597130535909571088176887887909547921) (27257172241116531425188943311055299025015440863121) := rfl
  have hBridge2 : q11EdgeS004G005082P05LogP1 = N3.frac (7377528149531558101161) (5220840185364471719608489) := rfl
  have hBridge3 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt4 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge8 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge10 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge9.trans hBridge8
  have hInt11 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27257172241116531425188943311055299025015440863121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7377528149531558101161 : Int) * (7377528149531558101161 : Int) * (27257172241116531425188943311055299025015440863121 : Int) = (54427921597130535909571088176887887909547921 : Int) * 5220840185364471719608489 * 5220840185364471719608489 := rfl
  have hBridge15 : (q11EdgeS004G005082P05LogP1 * (q11EdgeS004G005082P05LogY ^ 2)) = N3.frac (54427921597130535909571088176887887909547921) (27257172241116531425188943311055299025015440863121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27257172241116531425188943311055299025015440863121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27257172241116531425188943311055299025015440863121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54427921597130535909571088176887887909547921 : Int) * 27257172241116531425188943311055299025015440863121 = (54427921597130535909571088176887887909547921 : Int) * 27257172241116531425188943311055299025015440863121 := rfl
  have hBridge19 : (q11EdgeS004G005082P05LogP1 * (q11EdgeS004G005082P05LogY ^ 2)) = q11EdgeS004G005082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 1 q11EdgeS004G005082P05LogP1 q11EdgeS004G005082P05LogP2 q11EdgeS004G005082P05LogP1_exact hBridge19
theorem q11EdgeS004G005082P05LogP3_exact : (q11EdgeS004G005082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P05LogP3 := by
  have hBridge1 : q11EdgeS004G005082P05LogP3 = N3.frac (401543523703327168954626511635893415907097576025507331608695236281) (142305340175822164970826270623725351065747605369780330898742175170358634169) := rfl
  have hBridge2 : q11EdgeS004G005082P05LogP2 = N3.frac (54427921597130535909571088176887887909547921) (27257172241116531425188943311055299025015440863121) := rfl
  have hBridge3 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt4 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge8 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge10 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge9.trans hBridge8
  have hInt11 : (27257172241116531425188943311055299025015440863121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142305340175822164970826270623725351065747605369780330898742175170358634169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54427921597130535909571088176887887909547921 : Int) * (7377528149531558101161 : Int) * (142305340175822164970826270623725351065747605369780330898742175170358634169 : Int) = (401543523703327168954626511635893415907097576025507331608695236281 : Int) * 27257172241116531425188943311055299025015440863121 * 5220840185364471719608489 := rfl
  have hBridge15 : (q11EdgeS004G005082P05LogP2 * (q11EdgeS004G005082P05LogY ^ 2)) = N3.frac (401543523703327168954626511635893415907097576025507331608695236281) (142305340175822164970826270623725351065747605369780330898742175170358634169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142305340175822164970826270623725351065747605369780330898742175170358634169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142305340175822164970826270623725351065747605369780330898742175170358634169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (401543523703327168954626511635893415907097576025507331608695236281 : Int) * 142305340175822164970826270623725351065747605369780330898742175170358634169 = (401543523703327168954626511635893415907097576025507331608695236281 : Int) * 142305340175822164970826270623725351065747605369780330898742175170358634169 := rfl
  have hBridge19 : (q11EdgeS004G005082P05LogP2 * (q11EdgeS004G005082P05LogY ^ 2)) = q11EdgeS004G005082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 2 q11EdgeS004G005082P05LogP2 q11EdgeS004G005082P05LogP3 q11EdgeS004G005082P05LogP2_exact hBridge19
theorem q11EdgeS004G005082P05LogP4_exact : (q11EdgeS004G005082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P05LogP4 := by
  have hBridge1 : q11EdgeS004G005082P05LogP4 = N3.frac (2962398649383388626912473578002942812509501511989206700843891073316885569143274595422241) (742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641) := rfl
  have hBridge2 : q11EdgeS004G005082P05LogP3 = N3.frac (401543523703327168954626511635893415907097576025507331608695236281) (142305340175822164970826270623725351065747605369780330898742175170358634169) := rfl
  have hBridge3 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt4 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge8 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge10 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge9.trans hBridge8
  have hInt11 : (142305340175822164970826270623725351065747605369780330898742175170358634169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (401543523703327168954626511635893415907097576025507331608695236281 : Int) * (7377528149531558101161 : Int) * (742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641 : Int) = (2962398649383388626912473578002942812509501511989206700843891073316885569143274595422241 : Int) * 142305340175822164970826270623725351065747605369780330898742175170358634169 * 5220840185364471719608489 := rfl
  have hBridge15 : (q11EdgeS004G005082P05LogP3 * (q11EdgeS004G005082P05LogY ^ 2)) = N3.frac (2962398649383388626912473578002942812509501511989206700843891073316885569143274595422241) (742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2962398649383388626912473578002942812509501511989206700843891073316885569143274595422241 : Int) * 742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641 = (2962398649383388626912473578002942812509501511989206700843891073316885569143274595422241 : Int) * 742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641 := rfl
  have hBridge19 : (q11EdgeS004G005082P05LogP3 * (q11EdgeS004G005082P05LogY ^ 2)) = q11EdgeS004G005082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 3 q11EdgeS004G005082P05LogP3 q11EdgeS004G005082P05LogP4 q11EdgeS004G005082P05LogP3_exact hBridge19
theorem q11EdgeS004G005082P05LogP5_exact : (q11EdgeS004G005082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P05LogP5 := by
  have hBridge1 : q11EdgeS004G005082P05LogP5 = N3.frac (21855179425960218089001377842952775321394904634546056880638869637912462198585436068936291335658165928987321801) (3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449) := rfl
  have hBridge2 : q11EdgeS004G005082P05LogP4 = N3.frac (2962398649383388626912473578002942812509501511989206700843891073316885569143274595422241) (742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641) := rfl
  have hBridge3 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt4 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge8 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge10 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge9.trans hBridge8
  have hInt11 : (742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2962398649383388626912473578002942812509501511989206700843891073316885569143274595422241 : Int) * (7377528149531558101161 : Int) * (3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449 : Int) = (21855179425960218089001377842952775321394904634546056880638869637912462198585436068936291335658165928987321801 : Int) * 742953438581893596336742047169494816292809162654442463072653476582623217421613737934303921457860641 * 5220840185364471719608489 := rfl
  have hBridge15 : (q11EdgeS004G005082P05LogP4 * (q11EdgeS004G005082P05LogY ^ 2)) = N3.frac (21855179425960218089001377842952775321394904634546056880638869637912462198585436068936291335658165928987321801) (3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21855179425960218089001377842952775321394904634546056880638869637912462198585436068936291335658165928987321801 : Int) * 3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449 = (21855179425960218089001377842952775321394904634546056880638869637912462198585436068936291335658165928987321801 : Int) * 3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449 := rfl
  have hBridge19 : (q11EdgeS004G005082P05LogP4 * (q11EdgeS004G005082P05LogY ^ 2)) = q11EdgeS004G005082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 4 q11EdgeS004G005082P05LogP4 q11EdgeS004G005082P05LogP5 q11EdgeS004G005082P05LogP4_exact hBridge19
theorem q11EdgeS004G005082P05LogP6_exact : (q11EdgeS004G005082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P05LogP6 := by
  have hBridge1 : q11EdgeS004G005082P05LogP6 = N3.frac (161237201428084467981983019852684017716176106201769829479228374495912923837260646602235659513515861902280652822395242693182418710961) (20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561) := rfl
  have hBridge2 : q11EdgeS004G005082P05LogP5 = N3.frac (21855179425960218089001377842952775321394904634546056880638869637912462198585436068936291335658165928987321801) (3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449) := rfl
  have hBridge3 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hInt4 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge8 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge10 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge9.trans hBridge8
  have hInt11 : (3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21855179425960218089001377842952775321394904634546056880638869637912462198585436068936291335658165928987321801 : Int) * (7377528149531558101161 : Int) * (20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561 : Int) = (161237201428084467981983019852684017716176106201769829479228374495912923837260646602235659513515861902280652822395242693182418710961 : Int) * 3878841168003065018498014348062866372383483494518462574102898247199638840642763861450722928914874199766752697751684042581449 * 5220840185364471719608489 := rfl
  have hBridge15 : (q11EdgeS004G005082P05LogP5 * (q11EdgeS004G005082P05LogY ^ 2)) = N3.frac (161237201428084467981983019852684017716176106201769829479228374495912923837260646602235659513515861902280652822395242693182418710961) (20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161237201428084467981983019852684017716176106201769829479228374495912923837260646602235659513515861902280652822395242693182418710961 : Int) * 20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561 = (161237201428084467981983019852684017716176106201769829479228374495912923837260646602235659513515861902280652822395242693182418710961 : Int) * 20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561 := rfl
  have hBridge19 : (q11EdgeS004G005082P05LogP5 * (q11EdgeS004G005082P05LogY ^ 2)) = q11EdgeS004G005082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05LogY ^ 2) 5 q11EdgeS004G005082P05LogP5 q11EdgeS004G005082P05LogP6 q11EdgeS004G005082P05LogP5_exact hBridge19
def q11EdgeS004G005082P05LogPositive : QI := ⟨((211206524215 : Rat) / 274877906944), ((422413048431 : Rat) / 549755813888)⟩
theorem q11EdgeS004G005082P05LogPositive_exact : logPos q11EdgeS004G005082P05LogArgument q11EdgeS004G005082P05LogK = q11EdgeS004G005082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082P05LogArgument q11EdgeS004G005082P05LogK q11EdgeS004G005082P05LogDown q11EdgeS004G005082P05LogUp q11EdgeS004G005082P05LogY q11EdgeS004G005082P05LogH0 q11EdgeS004G005082P05LogP6 q11EdgeS004G005082P05LogPositive
    q11EdgeS004G005082P05LogDown_exact q11EdgeS004G005082P05LogUp_exact q11EdgeS004G005082P05LogY_exact q11EdgeS004G005082P05LogH0_exact q11EdgeS004G005082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P05LogDown = N3.frac (1185404166157) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082P05LogUp = N3.frac (592702083079) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082P05LogY = N3.frac (85892538381) (2284915793933) := rfl
  have hBridge7 : q11EdgeS004G005082P05LogH0 = N3.frac (1494057862199763548541920650190110717176129996854044235354334315531760921728000153751170178289358459960945120314309285709913708) (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865) := rfl
  have hBridge8 : q11EdgeS004G005082P05LogP6 = N3.frac (161237201428084467981983019852684017716176106201769829479228374495912923837260646602235659513515861902280652822395242693182418710961) (20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1185404166157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185404166156 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2284915793933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2284915793932 rfl
  have hInt15 : (0 : Int) * 2284915793933 ≤ (85892538381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85892538381 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G005082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85892538381 : Int) * (1494057862199763548541920650190110717176129996854044235354334315531760921728000153751170178289358459960945120314309285709913708 : Int) * (3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 : Int) = (128328422272427999682261676033910559721690181691831403740243957331517139394038190048446285662381334446062530507631473106343457996588026748 : Int) * 2284915793933 * 1493353849681180032121735524004203553367641145389608091029615825171860953647464086658528327632226566910199788634398356393857865 := rfl
  have hBridge21 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0) = N3.frac (128328422272427999682261676033910559721690181691831403740243957331517139394038190048446285662381334446062530507631473106343457996588026748) (3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (128328422272427999682261676033910559721690181691831403740243957331517139394038190048446285662381334446062530507631473106343457996588026748 : Int) * (3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 : Int) = (256656844544855999364523352067821119443380363383662807480487914663034278788076380096892571324762668892125061015262946212686915993176053496 : Int) * 1 * 3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) = N3.frac (256656844544855999364523352067821119443380363383662807480487914663034278788076380096892571324762668892125061015262946212686915993176053496) (3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (46271395249191118154705606530687527172370425598320253410745284273321391235467126612957037828106448147811654910046218847804400497614090035865669039983927160956413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85892538381 : Int) * (161237201428084467981983019852684017716176106201769829479228374495912923837260646602235659513515861902280652822395242693182418710961 : Int) * (46271395249191118154705606530687527172370425598320253410745284273321391235467126612957037828106448147811654910046218847804400497614090035865669039983927160956413 : Int) = (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141 : Int) * 2284915793933 * 20250809842556465962332478739110944780790840337914544483815476113662431157006790553296202912577571225346588059929371842671795375174819385927174320561 := rfl
  have hBridge31 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) = N3.frac (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141) (46271395249191118154705606530687527172370425598320253410745284273321391235467126612957037828106448147811654910046218847804400497614090035865669039983927160956413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2284915793933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (85892538381 : Int) * (85892538381 : Int) * (5220840185364471719608489 : Int) = (7377528149531558101161 : Int) * 2284915793933 * 2284915793933 := rfl
  have hBridge36 : (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) = N3.frac (7377528149531558101161) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G005082P05LogY ^ 2) = (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogY) := pow_two q11EdgeS004G005082P05LogY
  have hBridge38 : (q11EdgeS004G005082P05LogY ^ 2) = N3.frac (7377528149531558101161) (5220840185364471719608489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5220840185364471719608489 - (7377528149531558101161 : Int) * 1) * (5220840185364471719608489 : Int) = (5213462657214940161507328 : Int) * 1 * 5220840185364471719608489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2)) = N3.frac (5213462657214940161507328) (5220840185364471719608489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46271395249191118154705606530687527172370425598320253410745284273321391235467126612957037828106448147811654910046218847804400497614090035865669039983927160956413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5220840185364471719608489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46206009504972024226621607592215826480812689697475196959741381977643118032312787484511417675342470041104220377652550769472223210049050672640415353045971973963776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5213462657214940161507328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141 : Int) * 5220840185364471719608489 * (46206009504972024226621607592215826480812689697475196959741381977643118032312787484511417675342470041104220377652550769472223210049050672640415353045971973963776 : Int) = (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141 : Int) * 46271395249191118154705606530687527172370425598320253410745284273321391235467126612957037828106448147811654910046218847804400497614090035865669039983927160956413 * (5213462657214940161507328 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))) = N3.frac (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141) (46206009504972024226621607592215826480812689697475196959741381977643118032312787484511417675342470041104220377652550769472223210049050672640415353045971973963776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (46206009504972024226621607592215826480812689697475196959741381977643118032312787484511417675342470041104220377652550769472223210049050672640415353045971973963776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23103004752486012113310803796107913240406344848737598479870690988821559016156393742255708837671235020552110188826275384736111605024525336320207676522985986981888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141 : Int) * (23103004752486012113310803796107913240406344848737598479870690988821559016156393742255708837671235020552110188826275384736111605024525336320207676522985986981888 : Int) = (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141 : Int) * 1 * 46206009504972024226621607592215826480812689697475196959741381977643118032312787484511417675342470041104220377652550769472223210049050672640415353045971973963776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2)))) = N3.frac (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141) (23103004752486012113310803796107913240406344848737598479870690988821559016156393742255708837671235020552110188826275384736111605024525336320207676522985986981888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G005082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G005082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G005082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((592702083079 : Int) * 1099511627776 - (1185404166157 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G005082P05LogUp - q11EdgeS004G005082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1185404166157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1185404166157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1185404166157 : Int) = (1 : Int) * 1099511627776 * (1185404166157 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G005082P05LogUp - q11EdgeS004G005082P05LogDown) / q11EdgeS004G005082P05LogDown) = N3.frac (1) (1185404166157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23103004752486012113310803796107913240406344848737598479870690988821559016156393742255708837671235020552110188826275384736111605024525336320207676522985986981888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((256656844544855999364523352067821119443380363383662807480487914663034278788076380096892571324762668892125061015262946212686915993176053496 : Int) * 23103004752486012113310803796107913240406344848737598479870690988821559016156393742255708837671235020552110188826275384736111605024525336320207676522985986981888 - (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141 : Int) * 3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045) * (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 : Int) = (669035437376613383542002458071156521181470876482045505969602166321004280812232989468181369219391489968786780679185113995885532184172050475440959340612795272765059 : Int) * 3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 * 23103004752486012113310803796107913240406344848737598479870690988821559016156393742255708837671235020552110188826275384736111605024525336320207676522985986981888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))))) = N3.frac (669035437376613383542002458071156521181470876482045505969602166321004280812232989468181369219391489968786780679185113995885532184172050475440959340612795272765059) (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G005082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((669035437376613383542002458071156521181470876482045505969602166321004280812232989468181369219391489968786780679185113995885532184172050475440959340612795272765059 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880) * (848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 : Int) = (651773618787418509410711893089378350051694314965122100014739092808745273271582814210979651861534513984479221484969104659148293682323505944957372205460750873391075914919837751571 : Int) * 8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))))) + ((q11EdgeS004G005082P05LogK : Rat) * L2.lo)) = N3.frac (651773618787418509410711893089378350051694314965122100014739092808745273271582814210979651861534513984479221484969104659148293682323505944957372205460750873391075914919837751571) (848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23103004752486012113310803796107913240406344848737598479870690988821559016156393742255708837671235020552110188826275384736111605024525336320207676522985986981888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((256656844544855999364523352067821119443380363383662807480487914663034278788076380096892571324762668892125061015262946212686915993176053496 : Int) * 23103004752486012113310803796107913240406344848737598479870690988821559016156393742255708837671235020552110188826275384736111605024525336320207676522985986981888 + (13849072512106773177452442149186946957551940166490647208672448398654442338325839886183403625171508956693936643981319359375980706165630237894141 : Int) * 3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045) * (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 : Int) = (669035437376613394205788292393371867819851331355994663284596094518802631490018256432101969730288202330007572061247010650216748049787957194946103088148078451253629 : Int) * 3412187797067175412023741767335914541372363503549333853922655178588543597074477915759475966797159708168154096763215110373462030451231333045 * 23103004752486012113310803796107913240406344848737598479870690988821559016156393742255708837671235020552110188826275384736111605024525336320207676522985986981888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))))) = N3.frac (669035437376613394205788292393371867819851331355994663284596094518802631490018256432101969730288202330007572061247010650216748049787957194946103088148078451253629) (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1185404166157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((669035437376613394205788292393371867819851331355994663284596094518802631490018256432101969730288202330007572061247010650216748049787957194946103088148078451253629 : Int) * 1185404166157 + (1 : Int) * 8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880) * (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 : Int) = (669035437384116874523849759585557363405774912284734575070051899357296555486445947537230972699612332777107364861129827118331399367479886675694029973707763108569469 : Int) * 8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 * 1185404166157 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))))) + ((q11EdgeS004G005082P05LogUp - q11EdgeS004G005082P05LogDown) / q11EdgeS004G005082P05LogDown)) = N3.frac (669035437384116874523849759585557363405774912284734575070051899357296555486445947537230972699612332777107364861129827118331399367479886675694029973707763108569469) (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G005082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((669035437384116874523849759585557363405774912284734575070051899357296555486445947537230972699612332777107364861129827118331399367479886675694029973707763108569469 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880) * (848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 : Int) = (651773618788134098074837522356509006950948989424979145731788326798752316164893663791720189857964057899187266689555909869772838742100379745557087781730798069806756795987242460909 : Int) * 8894656829707114663624659461501546597556442766763975414750216030696300221220211590768447902503425482912562422698116023123402967934442254483279955461349604988026880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))))) + ((q11EdgeS004G005082P05LogUp - q11EdgeS004G005082P05LogDown) / q11EdgeS004G005082P05LogDown)) + ((q11EdgeS004G005082P05LogK : Rat) * L2.hi)) = N3.frac (651773618788134098074837522356509006950948989424979145731788326798752316164893663791720189857964057899187266689555909869772838742100379745557087781730798069806756795987242460909) (848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (844826096860 : Int) * 848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 ≤ (651773618787418509410711893089378350051694314965122100014739092808745273271582814210979651861534513984479221484969104659148293682323505944957372205460750873391075914919837751571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362125321110278590115779312572632968387174182476845558044845885765155394177385448338815679275258635897767106122384238233860801386160779108378357616335460565499290783646111236096 rfl
  have hInt114 : (651773618787418509410711893089378350051694314965122100014739092808745273271582814210979651861534513984479221484969104659148293682323505944957372205460750873391075914919837751571 : Int) * 1099511627776 < ((844826096860 : Int)+1) * 848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486135256063632949307653939905160400673002930747563108065213473851725043789935145568392563379868458648795319748331477472335312956952381452542353468159092522500709216353888763903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))))) + ((q11EdgeS004G005082P05LogK : Rat) * L2.lo))) = N3.frac (844826096860) 1099511627776 := root129_rdn_cert (844826096860 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((844826096862 : Int)-1) * 848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 < (651773618788134098074837522356509006950948989424979145731788326798752316164893663791720189857964057899187266689555909869772838742100379745557087781730798069806756795987242460909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300662800847191021955480560266511555861390973867689271821337575476739880691580926395832942378049632049433818876900590782394422900968536814759118015191385751283303123638638608383 rfl
  have hInt118 : (651773618788134098074837522356509006950948989424979145731788326798752316164893663791720189857964057899187266689555909869772838742100379745557087781730798069806756795987242460909 : Int) * 1099511627776 ≤ (844826096862 : Int) * 848260577173911539423433252477793369060177113224408666110059359616880437967320593907208242655127094546562425870715715706196114343113160560920711084494553088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547597776326720517467952692211281813198786139356719394288721784140140557275739667511375300277077462497128606993815124923801691442144623746161593069303167336716696876361361391616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))))) + ((q11EdgeS004G005082P05LogUp - q11EdgeS004G005082P05LogDown) / q11EdgeS004G005082P05LogDown)) + ((q11EdgeS004G005082P05LogK : Rat) * L2.hi))) = N3.frac (844826096862) 1099511627776 := root129_rup_cert (844826096862 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G005082P05LogPositive.lo = N3.frac (211206524215) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G005082P05LogPositive.hi = N3.frac (422413048431) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (844826096860 : Int) * 274877906944 = (211206524215 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))))) + ((q11EdgeS004G005082P05LogK : Rat) * L2.lo))) = q11EdgeS004G005082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (844826096862 : Int) * 549755813888 = (422413048431 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P05LogY * q11EdgeS004G005082P05LogP6) / ((1 : Rat) - (q11EdgeS004G005082P05LogY ^ 2))))) + ((q11EdgeS004G005082P05LogUp - q11EdgeS004G005082P05LogDown) / q11EdgeS004G005082P05LogDown)) + ((q11EdgeS004G005082P05LogK : Rat) * L2.hi))) = q11EdgeS004G005082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G005082P05LogValue : QI := ⟨((211206524215 : Rat) / 274877906944), ((422413048431 : Rat) / 549755813888)⟩
theorem q11EdgeS004G005082P05LogValue_exact : logI q11EdgeS004G005082P05LogArgument = q11EdgeS004G005082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082P05LogArgument q11EdgeS004G005082P05LogK q11EdgeS004G005082P05LogPositive q11EdgeS004G005082P05LogValue q11EdgeS004G005082P05LogK_exact q11EdgeS004G005082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P05LogArgument = N3.frac (25252019383055058671639479122676011634889) (11711148707407811164520299078398006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11711148707407811164520299078398006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11711148707407811164520299078398006249999 rfl
  have hInt7 : (0 : Int) * 11711148707407811164520299078398006250000 < (25252019383055058671639479122676011634889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25252019383055058671639479122676011634888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P05LogPositive.lo = N3.frac (211206524215) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G005082P05LogPositive.hi = N3.frac (422413048431) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G005082P05LogValue.lo = N3.frac (211206524215) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G005082P05LogValue.hi = N3.frac (422413048431) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (211206524215 : Int) * 274877906944 = (211206524215 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G005082P05LogPositive.lo = q11EdgeS004G005082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422413048431 : Int) * 549755813888 = (422413048431 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G005082P05LogPositive.hi = q11EdgeS004G005082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082P05AtanMagnitude : Rat := ((144714843953706941917 : Rat) / 65647797545000000000)
def q11EdgeS004G005082P05AtanReduced : Rat := ((65647797545000000000 : Rat) / 144714843953706941917)
def q11EdgeS004G005082P05AtanRatio : Rat := ((-13419248863706941917 : Rat) / 355077485452413883834)
def q11EdgeS004G005082P05AtanDown : Rat := ((-5194155067 : Rat) / 137438953472)
def q11EdgeS004G005082P05AtanUp : Rat := ((-41553240535 : Rat) / 1099511627776)
def q11EdgeS004G005082P05AtanIndex : Nat := 2
theorem q11EdgeS004G005082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082P05AtanArgument = q11EdgeS004G005082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082P05AtanArgument = N3.frac (144714843953706941917) (65647797545000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65647797545000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65647797544999999999 rfl
  have hInt5 : (0 : Int) * 65647797545000000000 ≤ (144714843953706941917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144714843953706941917 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082P05AtanMagnitude = N3.frac (144714843953706941917) (65647797545000000000) := rfl
  have hInt8 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (144714843953706941917 : Int) * 65647797545000000000 = (144714843953706941917 : Int) * 65647797545000000000 := rfl
  have hBridge11 : q11EdgeS004G005082P05AtanArgument = q11EdgeS004G005082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082P05AtanMagnitude = q11EdgeS004G005082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G005082P05AtanMagnitude = N3.frac (144714843953706941917) (65647797545000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65647797545000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65647797544999999999 rfl
  have hInt5 : (1 : Int) * 65647797545000000000 < (144714843953706941917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79067046408706941916 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65647797545000000000 * (144714843953706941917 : Int) = (65647797545000000000 : Int) * 1 * (144714843953706941917 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082P05AtanMagnitude) = N3.frac (65647797545000000000) (144714843953706941917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082P05AtanReduced = N3.frac (65647797545000000000) (144714843953706941917) := rfl
  have hInt14 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65647797545000000000 : Int) * 144714843953706941917 = (65647797545000000000 : Int) * 144714843953706941917 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082P05AtanMagnitude) = q11EdgeS004G005082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082P05AtanIndex_exact : atIdx q11EdgeS004G005082P05AtanReduced = q11EdgeS004G005082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G005082P05AtanReduced = N3.frac (65647797545000000000) (144714843953706941917) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (144714843953706941917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144714843953706941916 rfl
  have hInt12 : (1 : Int) * 144714843953706941917 ≤ (65647797545000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380467536406293058083 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (144714843953706941917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144714843953706941916 rfl
  have hInt24 : (3 : Int) * 144714843953706941917 ≤ (65647797545000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91037848498879174249 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (144714843953706941917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144714843953706941916 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (65647797545000000000 : Int) * 8 < (5 : Int) * 144714843953706941917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198391839408534709584 rfl
  have hBridge37 : q11EdgeS004G005082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G005082P05AtanIndex]
theorem q11EdgeS004G005082P05AtanRatio_exact : (q11EdgeS004G005082P05AtanReduced - (q11EdgeS004G005082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082P05AtanReduced * ((q11EdgeS004G005082P05AtanIndex : Rat) / 4)) = q11EdgeS004G005082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G005082P05AtanReduced = N3.frac (65647797545000000000) (144714843953706941917) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G005082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G005082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289429687907413883834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65647797545000000000 : Int) * 2 - (1 : Int) * 144714843953706941917) * (289429687907413883834 : Int) = (-13419248863706941917 : Int) * 144714843953706941917 * 2 := rfl
  have hBridge16 : (q11EdgeS004G005082P05AtanReduced - ((q11EdgeS004G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-13419248863706941917) (289429687907413883834) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65647797545000000000 : Int) * (1 : Int) * (144714843953706941917 : Int) = (32823898772500000000 : Int) * 144714843953706941917 * 2 := rfl
  have hBridge22 : (q11EdgeS004G005082P05AtanReduced * ((q11EdgeS004G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (32823898772500000000) (144714843953706941917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 144714843953706941917 + (32823898772500000000 : Int) * 1) * (144714843953706941917 : Int) = (177538742726206941917 : Int) * 1 * 144714843953706941917 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082P05AtanReduced * ((q11EdgeS004G005082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (177538742726206941917) (144714843953706941917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (289429687907413883834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (144714843953706941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355077485452413883834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177538742726206941917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-13419248863706941917 : Int) * 144714843953706941917 * (355077485452413883834 : Int) = (-13419248863706941917 : Int) * 289429687907413883834 * (177538742726206941917 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P05AtanReduced - ((q11EdgeS004G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P05AtanReduced * ((q11EdgeS004G005082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-13419248863706941917) (355077485452413883834) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082P05AtanRatio = N3.frac (-13419248863706941917) (355077485452413883834) := rfl
  have hInt35 : (355077485452413883834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (355077485452413883834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-13419248863706941917 : Int) * 355077485452413883834 = (-13419248863706941917 : Int) * 355077485452413883834 := rfl
  have hBridge38 : ((q11EdgeS004G005082P05AtanReduced - ((q11EdgeS004G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P05AtanReduced * ((q11EdgeS004G005082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082P05AtanDown_exact : rdn q11EdgeS004G005082P05AtanRatio = q11EdgeS004G005082P05AtanDown := by
  have hBridge1 : q11EdgeS004G005082P05AtanRatio = N3.frac (-13419248863706941917) (355077485452413883834) := rfl
  have hInt2 : 0 < (355077485452413883834 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-41553240536 : Int) * 355077485452413883834 ≤ (-13419248863706941917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256536820188408008432 rfl
  have hInt4 : (-13419248863706941917 : Int) * 1099511627776 < ((-41553240536 : Int)+1) * 355077485452413883834 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98540665264005875401 rfl
  have hBridge5 : (rdn q11EdgeS004G005082P05AtanRatio) = N3.frac (-41553240536) 1099511627776 := root129_rdn_cert (-41553240536 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41553240536 : Int) * 137438953472 = (-5194155067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082P05AtanRatio) = q11EdgeS004G005082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082P05AtanUp_exact : rup q11EdgeS004G005082P05AtanRatio = q11EdgeS004G005082P05AtanUp := by
  have hBridge1 : q11EdgeS004G005082P05AtanRatio = N3.frac (-13419248863706941917) (355077485452413883834) := rfl
  have hInt2 : 0 < (355077485452413883834 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-41553240535 : Int)-1) * 355077485452413883834 < (-13419248863706941917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256536820188408008431 rfl
  have hInt4 : (-13419248863706941917 : Int) * 1099511627776 ≤ (-41553240535 : Int) * 355077485452413883834 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98540665264005875402 rfl
  have hBridge5 : (rup q11EdgeS004G005082P05AtanRatio) = N3.frac (-41553240535) 1099511627776 := root129_rup_cert (-41553240535 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P05AtanUp = N3.frac (-41553240535) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41553240535 : Int) * 1099511627776 = (-41553240535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082P05AtanRatio) = q11EdgeS004G005082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082P05AtanH0 : Rat := ((8329040988105027829163846767968367852676998242542148779665344787115511652428790086509481221951076567141973609787677 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G005082P05AtanH1 : Rat := ((146922648001973880376507181929619612115948083924197832240016946011753409212403294789866499547 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G005082P05AtanH2 : Rat := ((4666050921468867648863229288711656501754733587964824351678522316197997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G005082P05AtanH3 : Rat := ((35285185236437140928540082944183110643709265615 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G005082P05AtanH4 : Rat := ((207541312024524013432223 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G005082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P05AtanP1 : Rat := ((26979246860041774489 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G005082P05AtanP2 : Rat := ((727879761135073948102364454187931211121 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G005082P05AtanP3 : Rat := ((19637647760091400655283378933384545772297701066371730892169 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G005082P05AtanP4 : Rat := ((529808946670052307142395856354373884004924530920263019083237925981405874076641 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G005082P05AtanP5 : Rat := ((14293846360870048661522008667159897294440785747286729963738325580534556359391065152488410024611449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G005082P05AtanP6 : Rat := ((385637209549422805346984711032606660073288240119186009259206520561010763861436885466083619440801868560500760705524561 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G005082P05AtanH6_exact : hsum (-q11EdgeS004G005082P05AtanDown ^ 2) 6 0 = q11EdgeS004G005082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge8 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (-26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082P05AtanH5_exact : hsum (-q11EdgeS004G005082P05AtanDown ^ 2) 5 1 = q11EdgeS004G005082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge8 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (-26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-26979246860041774489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH6)) = q11EdgeS004G005082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P05AtanDown ^ 2) 5 0 q11EdgeS004G005082P05AtanH6 q11EdgeS004G005082P05AtanH5 q11EdgeS004G005082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_44abc04bb46d8e4f : q11EdgeS004G005082P05AtanH4 = N3.frac (207541312024524013432223) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanH4_exact : hsum (-q11EdgeS004G005082P05AtanDown ^ 2) 4 2 = q11EdgeS004G005082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge8 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (-26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P05AtanH4 = N3.frac (207541312024524013432223) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_44abc04bb46d8e4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-26979246860041774489 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-26979246860041774489 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH5) = N3.frac (-26979246860041774489) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-26979246860041774489 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207541312024524013432223 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH5)) = N3.frac (207541312024524013432223) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207541312024524013432223 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207541312024524013432223 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH5)) = q11EdgeS004G005082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P05AtanDown ^ 2) 4 1 q11EdgeS004G005082P05AtanH5 q11EdgeS004G005082P05AtanH4 q11EdgeS004G005082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f7d4a04bfaa243d8 : q11EdgeS004G005082P05AtanH3 = N3.frac (35285185236437140928540082944183110643709265615) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanH3_exact : hsum (-q11EdgeS004G005082P05AtanDown ^ 2) 3 3 = q11EdgeS004G005082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge8 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (-26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P05AtanH3 = N3.frac (35285185236437140928540082944183110643709265615) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f7d4a04bfaa243d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P05AtanH4 = N3.frac (207541312024524013432223) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_44abc04bb46d8e4f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-26979246860041774489 : Int) * (207541312024524013432223 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5599308290766589664642114241699140251959047 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH4) = N3.frac (-5599308290766589664642114241699140251959047) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5599308290766589664642114241699140251959047 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35285185236437140928540082944183110643709265615 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH4)) = N3.frac (35285185236437140928540082944183110643709265615) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35285185236437140928540082944183110643709265615 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35285185236437140928540082944183110643709265615 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH4)) = q11EdgeS004G005082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P05AtanDown ^ 2) 3 2 q11EdgeS004G005082P05AtanH4 q11EdgeS004G005082P05AtanH3 q11EdgeS004G005082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_947c3ec35ea65de9 : q11EdgeS004G005082P05AtanH2 = N3.frac (4666050921468867648863229288711656501754733587964824351678522316197997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanH2_exact : hsum (-q11EdgeS004G005082P05AtanDown ^ 2) 2 4 = q11EdgeS004G005082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge8 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (-26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P05AtanH2 = N3.frac (4666050921468867648863229288711656501754733587964824351678522316197997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_947c3ec35ea65de9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P05AtanH3 = N3.frac (35285185236437140928540082944183110643709265615) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f7d4a04bfaa243d8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-26979246860041774489 : Int) * (35285185236437140928540082944183110643709265615 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-951967722996139112566215022898902490580336648065966134535631895735 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH3) = N3.frac (-951967722996139112566215022898902490580336648065966134535631895735) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-951967722996139112566215022898902490580336648065966134535631895735 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666050921468867648863229288711656501754733587964824351678522316197997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH3)) = N3.frac (4666050921468867648863229288711656501754733587964824351678522316197997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666050921468867648863229288711656501754733587964824351678522316197997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666050921468867648863229288711656501754733587964824351678522316197997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH3)) = q11EdgeS004G005082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P05AtanDown ^ 2) 2 3 q11EdgeS004G005082P05AtanH3 q11EdgeS004G005082P05AtanH2 q11EdgeS004G005082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_38fe6cffde67db63 : q11EdgeS004G005082P05AtanH1 = N3.frac (146922648001973880376507181929619612115948083924197832240016946011753409212403294789866499547) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanH1_exact : hsum (-q11EdgeS004G005082P05AtanDown ^ 2) 1 5 = q11EdgeS004G005082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge8 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (-26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P05AtanH1 = N3.frac (146922648001973880376507181929619612115948083924197832240016946011753409212403294789866499547) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_38fe6cffde67db63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P05AtanH2 = N3.frac (4666050921468867648863229288711656501754733587964824351678522316197997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_947c3ec35ea65de9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26979246860041774489 : Int) * (4666050921468867648863229288711656501754733587964824351678522316197997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-125886539671833975996241202432373884954790743561940852779442676015990864262573687747498533 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH2) = N3.frac (-125886539671833975996241202432373884954790743561940852779442676015990864262573687747498533) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-125886539671833975996241202432373884954790743561940852779442676015990864262573687747498533 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146922648001973880376507181929619612115948083924197832240016946011753409212403294789866499547 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH2)) = N3.frac (146922648001973880376507181929619612115948083924197832240016946011753409212403294789866499547) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146922648001973880376507181929619612115948083924197832240016946011753409212403294789866499547 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146922648001973880376507181929619612115948083924197832240016946011753409212403294789866499547 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH2)) = q11EdgeS004G005082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P05AtanDown ^ 2) 1 4 q11EdgeS004G005082P05AtanH2 q11EdgeS004G005082P05AtanH1 q11EdgeS004G005082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9eec454f11539b64 : q11EdgeS004G005082P05AtanH0 = N3.frac (8329040988105027829163846767968367852676998242542148779665344787115511652428790086509481221951076567141973609787677) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanH0_exact : hsum (-q11EdgeS004G005082P05AtanDown ^ 2) 0 6 = q11EdgeS004G005082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge8 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (-26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P05AtanH0 = N3.frac (8329040988105027829163846767968367852676998242542148779665344787115511652428790086509481221951076567141973609787677) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9eec454f11539b64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P05AtanH1 = N3.frac (146922648001973880376507181929619612115948083924197832240016946011753409212403294789866499547) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_38fe6cffde67db63
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26979246860041774489 : Int) * (146922648001973880376507181929619612115948083924197832240016946011753409212403294789866499547 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3963862389776276704492706335686214376303550192395452783436746436211122121859008250677016157824354207816794656483 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH1) = N3.frac (-3963862389776276704492706335686214376303550192395452783436746436211122121859008250677016157824354207816794656483) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3963862389776276704492706335686214376303550192395452783436746436211122121859008250677016157824354207816794656483 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329040988105027829163846767968367852676998242542148779665344787115511652428790086509481221951076567141973609787677 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH1)) = N3.frac (8329040988105027829163846767968367852676998242542148779665344787115511652428790086509481221951076567141973609787677) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329040988105027829163846767968367852676998242542148779665344787115511652428790086509481221951076567141973609787677 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329040988105027829163846767968367852676998242542148779665344787115511652428790086509481221951076567141973609787677 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P05AtanDown ^ 2)) * q11EdgeS004G005082P05AtanH1)) = q11EdgeS004G005082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P05AtanDown ^ 2) 0 5 q11EdgeS004G005082P05AtanH1 q11EdgeS004G005082P05AtanH0 q11EdgeS004G005082P05AtanH1_exact hBridge33
theorem q11EdgeS004G005082P05AtanP0_exact : (q11EdgeS004G005082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_665987b6dcb7fdd0 : q11EdgeS004G005082P05AtanP1 = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanP1_exact : (q11EdgeS004G005082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G005082P05AtanP1 = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_665987b6dcb7fdd0
  have hBridge2 : q11EdgeS004G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge10 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (26979246860041774489 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P05AtanP0 * (q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26979246860041774489 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (26979246860041774489 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P05AtanP0 * (q11EdgeS004G005082P05AtanDown ^ 2)) = q11EdgeS004G005082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05AtanDown ^ 2) 0 q11EdgeS004G005082P05AtanP0 q11EdgeS004G005082P05AtanP1 q11EdgeS004G005082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9c895e33a309718a : q11EdgeS004G005082P05AtanP2 = N3.frac (727879761135073948102364454187931211121) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanP2_exact : (q11EdgeS004G005082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G005082P05AtanP2 = N3.frac (727879761135073948102364454187931211121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9c895e33a309718a
  have hBridge2 : q11EdgeS004G005082P05AtanP1 = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_665987b6dcb7fdd0
  have hBridge3 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge10 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26979246860041774489 : Int) * (26979246860041774489 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (727879761135073948102364454187931211121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P05AtanP1 * (q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (727879761135073948102364454187931211121) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (727879761135073948102364454187931211121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (727879761135073948102364454187931211121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P05AtanP1 * (q11EdgeS004G005082P05AtanDown ^ 2)) = q11EdgeS004G005082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05AtanDown ^ 2) 1 q11EdgeS004G005082P05AtanP1 q11EdgeS004G005082P05AtanP2 q11EdgeS004G005082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_69e3cbfaeb05427f : q11EdgeS004G005082P05AtanP3 = N3.frac (19637647760091400655283378933384545772297701066371730892169) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanP3_exact : (q11EdgeS004G005082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G005082P05AtanP3 = N3.frac (19637647760091400655283378933384545772297701066371730892169) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_69e3cbfaeb05427f
  have hBridge2 : q11EdgeS004G005082P05AtanP2 = N3.frac (727879761135073948102364454187931211121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9c895e33a309718a
  have hBridge3 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge10 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (727879761135073948102364454187931211121 : Int) * (26979246860041774489 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (19637647760091400655283378933384545772297701066371730892169 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P05AtanP2 * (q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (19637647760091400655283378933384545772297701066371730892169) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19637647760091400655283378933384545772297701066371730892169 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (19637647760091400655283378933384545772297701066371730892169 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P05AtanP2 * (q11EdgeS004G005082P05AtanDown ^ 2)) = q11EdgeS004G005082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05AtanDown ^ 2) 2 q11EdgeS004G005082P05AtanP2 q11EdgeS004G005082P05AtanP3 q11EdgeS004G005082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5000aa69c418f0ec : q11EdgeS004G005082P05AtanP4 = N3.frac (529808946670052307142395856354373884004924530920263019083237925981405874076641) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanP4_exact : (q11EdgeS004G005082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G005082P05AtanP4 = N3.frac (529808946670052307142395856354373884004924530920263019083237925981405874076641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5000aa69c418f0ec
  have hBridge2 : q11EdgeS004G005082P05AtanP3 = N3.frac (19637647760091400655283378933384545772297701066371730892169) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_69e3cbfaeb05427f
  have hBridge3 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge10 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19637647760091400655283378933384545772297701066371730892169 : Int) * (26979246860041774489 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (529808946670052307142395856354373884004924530920263019083237925981405874076641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P05AtanP3 * (q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (529808946670052307142395856354373884004924530920263019083237925981405874076641) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (529808946670052307142395856354373884004924530920263019083237925981405874076641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (529808946670052307142395856354373884004924530920263019083237925981405874076641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P05AtanP3 * (q11EdgeS004G005082P05AtanDown ^ 2)) = q11EdgeS004G005082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05AtanDown ^ 2) 3 q11EdgeS004G005082P05AtanP3 q11EdgeS004G005082P05AtanP4 q11EdgeS004G005082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_988a5445cb9902af : q11EdgeS004G005082P05AtanP5 = N3.frac (14293846360870048661522008667159897294440785747286729963738325580534556359391065152488410024611449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanP5_exact : (q11EdgeS004G005082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G005082P05AtanP5 = N3.frac (14293846360870048661522008667159897294440785747286729963738325580534556359391065152488410024611449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_988a5445cb9902af
  have hBridge2 : q11EdgeS004G005082P05AtanP4 = N3.frac (529808946670052307142395856354373884004924530920263019083237925981405874076641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5000aa69c418f0ec
  have hBridge3 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge10 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (529808946670052307142395856354373884004924530920263019083237925981405874076641 : Int) * (26979246860041774489 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (14293846360870048661522008667159897294440785747286729963738325580534556359391065152488410024611449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P05AtanP4 * (q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (14293846360870048661522008667159897294440785747286729963738325580534556359391065152488410024611449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14293846360870048661522008667159897294440785747286729963738325580534556359391065152488410024611449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (14293846360870048661522008667159897294440785747286729963738325580534556359391065152488410024611449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P05AtanP4 * (q11EdgeS004G005082P05AtanDown ^ 2)) = q11EdgeS004G005082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05AtanDown ^ 2) 4 q11EdgeS004G005082P05AtanP4 q11EdgeS004G005082P05AtanP5 q11EdgeS004G005082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0e6f1ed82ffeebf6 : q11EdgeS004G005082P05AtanP6 = N3.frac (385637209549422805346984711032606660073288240119186009259206520561010763861436885466083619440801868560500760705524561) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanP6_exact : (q11EdgeS004G005082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G005082P05AtanP6 = N3.frac (385637209549422805346984711032606660073288240119186009259206520561010763861436885466083619440801868560500760705524561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0e6f1ed82ffeebf6
  have hBridge2 : q11EdgeS004G005082P05AtanP5 = N3.frac (14293846360870048661522008667159897294440785747286729963738325580534556359391065152488410024611449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_988a5445cb9902af
  have hBridge3 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5194155067 : Int) * (-5194155067 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26979246860041774489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P05AtanDown ^ 2) = (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanDown) := pow_two q11EdgeS004G005082P05AtanDown
  have hBridge10 : (q11EdgeS004G005082P05AtanDown ^ 2) = N3.frac (26979246860041774489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14293846360870048661522008667159897294440785747286729963738325580534556359391065152488410024611449 : Int) * (26979246860041774489 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (385637209549422805346984711032606660073288240119186009259206520561010763861436885466083619440801868560500760705524561 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P05AtanP5 * (q11EdgeS004G005082P05AtanDown ^ 2)) = N3.frac (385637209549422805346984711032606660073288240119186009259206520561010763861436885466083619440801868560500760705524561) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385637209549422805346984711032606660073288240119186009259206520561010763861436885466083619440801868560500760705524561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (385637209549422805346984711032606660073288240119186009259206520561010763861436885466083619440801868560500760705524561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P05AtanP5 * (q11EdgeS004G005082P05AtanDown ^ 2)) = q11EdgeS004G005082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P05AtanDown ^ 2) 5 q11EdgeS004G005082P05AtanP5 q11EdgeS004G005082P05AtanP6 q11EdgeS004G005082P05AtanP5_exact hBridge19
def q11EdgeS004G005082P05AtanSeries : QI := ⟨((-10623630123368296800138065162550317605321488304822891298941490211649552548588533779150136544686843086878384307440120628408004862777480093751192938883 : Rat) / (45045 * 2 ^ 481)), ((-10623630123112512018007678591380326715823171447347975884565304563723855370250070732285145490465769091678167008669652325194510062272174665768820971133 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G005082P05AtanShifted : QI := ⟨((11422333498216776241621033350270013431934995661006480046735882774149528838863889563648880744240967769283881353530573369472046475470836319005408064798654342447057901 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2284466699648233955874477225513367742036250783047910499224134960412302931723113691869440623224325501944790027946323457900438111483823959179175768764917084493272887 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G005082P05AtanPositive : QI := ⟨((6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377 : Rat) / (859165191650390625 * 2 ^ 481)), ((30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G005082P05AtanValue : QI := ⟨((157357045411 : Rat) / 137438953472), ((629428181645 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0bdf2a5ba2fa181e : q11EdgeS004G005082P05AtanSeries.lo = N3.frac (-10623630123368296800138065162550317605321488304822891298941490211649552548588533779150136544686843086878384307440120628408004862777480093751192938883) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bb1c11f97b792a2 : q11EdgeS004G005082P05AtanSeries.hi = N3.frac (-10623630123112512018007678591380326715823171447347975884565304563723855370250070732285145490465769091678167008669652325194510062272174665768820971133) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanSeries_exact : atser q11EdgeS004G005082P05AtanRatio = q11EdgeS004G005082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082P05AtanRatio q11EdgeS004G005082P05AtanDown q11EdgeS004G005082P05AtanUp q11EdgeS004G005082P05AtanH0 q11EdgeS004G005082P05AtanP6 q11EdgeS004G005082P05AtanSeries
    q11EdgeS004G005082P05AtanDown_exact q11EdgeS004G005082P05AtanUp_exact q11EdgeS004G005082P05AtanH0_exact q11EdgeS004G005082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P05AtanDown = N3.frac (-5194155067) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G005082P05AtanUp = N3.frac (-41553240535) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P05AtanH0 = N3.frac (8329040988105027829163846767968367852676998242542148779665344787115511652428790086509481221951076567141973609787677) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9eec454f11539b64
  have hBridge7 : q11EdgeS004G005082P05AtanP6 = N3.frac (385637209549422805346984711032606660073288240119186009259206520561010763861436885466083619440801868560500760705524561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0e6f1ed82ffeebf6
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5194155067 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5194155066 rfl
  have hBridge11 : q11EdgeS004G005082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-5194155067 : Int) * (8329040988105027829163846767968367852676998242542148779665344787115511652428790086509481221951076567141973609787677 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-43262330451616417027027405063054471177702139935850397044966617190298071163760542884522590232538535977325447933658943283709359 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanH0) = N3.frac (-43262330451616417027027405063054471177702139935850397044966617190298071163760542884522590232538535977325447933658943283709359) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G005082P05AtanDown) = N3.frac (5194155067) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5194155067) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5194155067 : Int) * (385637209549422805346984711032606660073288240119186009259206520561010763861436885466083619440801868560500760705524561 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2003059466004875251318395329981544685637616703766582693909216465171413741752422884544356888564140732126593022275954893411100587 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G005082P05AtanDown) * q11EdgeS004G005082P05AtanP6) = N3.frac (2003059466004875251318395329981544685637616703766582693909216465171413741752422884544356888564140732126593022275954893411100587) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2003059466004875251318395329981544685637616703766582693909216465171413741752422884544356888564140732126593022275954893411100587 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2003059466004875251318395329981544685637616703766582693909216465171413741752422884544356888564140732126593022275954893411100587 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G005082P05AtanDown) * q11EdgeS004G005082P05AtanP6) / (13 : Rat)) = N3.frac (2003059466004875251318395329981544685637616703766582693909216465171413741752422884544356888564140732126593022275954893411100587) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-43262330451616417027027405063054471177702139935850397044966617190298071163760542884522590232538535977325447933658943283709359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2003059466004875251318395329981544685637616703766582693909216465171413741752422884544356888564140732126593022275954893411100587 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-10623630123368296800138065162550317605321488304822891298941490211649552548588533779150136544686843086878384307440120628408004862777480093751192938883 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanH0) - (((-q11EdgeS004G005082P05AtanDown) * q11EdgeS004G005082P05AtanP6) / (13 : Rat))) = N3.frac (-10623630123368296800138065162550317605321488304822891298941490211649552548588533779150136544686843086878384307440120628408004862777480093751192938883) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-43262330451616417027027405063054471177702139935850397044966617190298071163760542884522590232538535977325447933658943283709359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2003059466004875251318395329981544685637616703766582693909216465171413741752422884544356888564140732126593022275954893411100587 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-10623630123368296786256863063136532113685008668050786627472806454547134479797663675512239314342552496985991069690625354770715218405112682412265870973 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanH0) + (((-q11EdgeS004G005082P05AtanDown) * q11EdgeS004G005082P05AtanP6) / (13 : Rat))) = N3.frac (-10623630123368296786256863063136532113685008668050786627472806454547134479797663675512239314342552496985991069690625354770715218405112682412265870973) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-41553240535 : Int) * 137438953472 - (-5194155067 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G005082P05AtanUp - q11EdgeS004G005082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10623630123368296786256863063136532113685008668050786627472806454547134479797663675512239314342552496985991069690625354770715218405112682412265870973 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-10623630123112512018007678591380326715823171447347975884565304563723855370250070732285145490465769091678167008669652325194510062272174665768820971133 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanH0) + (((-q11EdgeS004G005082P05AtanDown) * q11EdgeS004G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P05AtanUp - q11EdgeS004G005082P05AtanDown)) = N3.frac (-10623630123112512018007678591380326715823171447347975884565304563723855370250070732285145490465769091678167008669652325194510062272174665768820971133) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G005082P05AtanSeries.lo = N3.frac (-10623630123368296800138065162550317605321488304822891298941490211649552548588533779150136544686843086878384307440120628408004862777480093751192938883) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0bdf2a5ba2fa181e
  have hBridge53 : q11EdgeS004G005082P05AtanSeries.hi = N3.frac (-10623630123112512018007678591380326715823171447347975884565304563723855370250070732285145490465769091678167008669652325194510062272174665768820971133) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7bb1c11f97b792a2
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10623630123368296800138065162550317605321488304822891298941490211649552548588533779150136544686843086878384307440120628408004862777480093751192938883 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-10623630123368296800138065162550317605321488304822891298941490211649552548588533779150136544686843086878384307440120628408004862777480093751192938883 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanH0) - (((-q11EdgeS004G005082P05AtanDown) * q11EdgeS004G005082P05AtanP6) / (13 : Rat))) = q11EdgeS004G005082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10623630123112512018007678591380326715823171447347975884565304563723855370250070732285145490465769091678167008669652325194510062272174665768820971133 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-10623630123112512018007678591380326715823171447347975884565304563723855370250070732285145490465769091678167008669652325194510062272174665768820971133 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G005082P05AtanDown * q11EdgeS004G005082P05AtanH0) + (((-q11EdgeS004G005082P05AtanDown) * q11EdgeS004G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P05AtanUp - q11EdgeS004G005082P05AtanDown)) = q11EdgeS004G005082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fabf75b71558df9e : q11EdgeS004G005082P05AtanShifted.lo = N3.frac (11422333498216776241621033350270013431934995661006480046735882774149528838863889563648880744240967769283881353530573369472046475470836319005408064798654342447057901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a4475f41b1a1022 : q11EdgeS004G005082P05AtanShifted.hi = N3.frac (2284466699648233955874477225513367742036250783047910499224134960412302931723113691869440623224325501944790027946323457900438111483823959179175768764917084493272887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanShifted_exact : atanS q11EdgeS004G005082P05AtanReduced = q11EdgeS004G005082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082P05AtanReduced q11EdgeS004G005082P05AtanRatio q11EdgeS004G005082P05AtanIndex q11EdgeS004G005082P05AtanSeries q11EdgeS004G005082P05AtanShifted
    q11EdgeS004G005082P05AtanIndex_exact q11EdgeS004G005082P05AtanRatio_exact q11EdgeS004G005082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082P05AtanSeries.lo = N3.frac (-10623630123368296800138065162550317605321488304822891298941490211649552548588533779150136544686843086878384307440120628408004862777480093751192938883) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0bdf2a5ba2fa181e
  have hBridge9 : q11EdgeS004G005082P05AtanSeries.hi = N3.frac (-10623630123112512018007678591380326715823171447347975884565304563723855370250070732285145490465769091678167008669652325194510062272174665768820971133) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7bb1c11f97b792a2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-10623630123368296800138065162550317605321488304822891298941490211649552548588533779150136544686843086878384307440120628408004862777480093751192938883 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (11422333498216776241621033350270013431934995661006480046735882774149528838863889563648880744240967769283881353530573369472046475470836319005408064798654342447057901 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G005082P05AtanSeries.lo) = N3.frac (11422333498216776241621033350270013431934995661006480046735882774149528838863889563648880744240967769283881353530573369472046475470836319005408064798654342447057901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-10623630123112512018007678591380326715823171447347975884565304563723855370250070732285145490465769091678167008669652325194510062272174665768820971133 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2284466699648233955874477225513367742036250783047910499224134960412302931723113691869440623224325501944790027946323457900438111483823959179175768764917084493272887 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G005082P05AtanSeries.hi) = N3.frac (2284466699648233955874477225513367742036250783047910499224134960412302931723113691869440623224325501944790027946323457900438111483823959179175768764917084493272887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082P05AtanShifted.lo = N3.frac (11422333498216776241621033350270013431934995661006480046735882774149528838863889563648880744240967769283881353530573369472046475470836319005408064798654342447057901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fabf75b71558df9e
  have hBridge21 : q11EdgeS004G005082P05AtanShifted.hi = N3.frac (2284466699648233955874477225513367742036250783047910499224134960412302931723113691869440623224325501944790027946323457900438111483823959179175768764917084493272887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a4475f41b1a1022
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11422333498216776241621033350270013431934995661006480046735882774149528838863889563648880744240967769283881353530573369472046475470836319005408064798654342447057901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (11422333498216776241621033350270013431934995661006480046735882774149528838863889563648880744240967769283881353530573369472046475470836319005408064798654342447057901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G005082P05AtanSeries.lo) = q11EdgeS004G005082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2284466699648233955874477225513367742036250783047910499224134960412302931723113691869440623224325501944790027946323457900438111483823959179175768764917084493272887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2284466699648233955874477225513367742036250783047910499224134960412302931723113691869440623224325501944790027946323457900438111483823959179175768764917084493272887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G005082P05AtanSeries.hi) = q11EdgeS004G005082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ef481f68be04a690 : q11EdgeS004G005082P05AtanPositive.lo = N3.frac (6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c0206d40ca600e4 : q11EdgeS004G005082P05AtanPositive.hi = N3.frac (30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P05AtanPositive_exact : atanP q11EdgeS004G005082P05AtanMagnitude = q11EdgeS004G005082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082P05AtanMagnitude q11EdgeS004G005082P05AtanReduced q11EdgeS004G005082P05AtanShifted q11EdgeS004G005082P05AtanPositive
    q11EdgeS004G005082P05AtanReduced_exact q11EdgeS004G005082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P05AtanMagnitude = N3.frac (144714843953706941917) (65647797545000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65647797545000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65647797544999999999 rfl
  have hInt7 : (1 : Int) * 65647797545000000000 < (144714843953706941917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79067046408706941916 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082P05AtanShifted.lo = N3.frac (11422333498216776241621033350270013431934995661006480046735882774149528838863889563648880744240967769283881353530573369472046475470836319005408064798654342447057901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fabf75b71558df9e
  have hBridge24 : q11EdgeS004G005082P05AtanShifted.hi = N3.frac (2284466699648233955874477225513367742036250783047910499224134960412302931723113691869440623224325501944790027946323457900438111483823959179175768764917084493272887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a4475f41b1a1022
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2284466699648233955874477225513367742036250783047910499224134960412302931723113691869440623224325501944790027946323457900438111483823959179175768764917084493272887 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P05AtanShifted.hi) = N3.frac (6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (11422333498216776241621033350270013431934995661006480046735882774149528838863889563648880744240967769283881353530573369472046475470836319005408064798654342447057901 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P05AtanShifted.lo) = N3.frac (30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082P05AtanPositive.lo = N3.frac (6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ef481f68be04a690
  have hBridge46 : q11EdgeS004G005082P05AtanPositive.hi = N3.frac (30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1c0206d40ca600e4
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P05AtanShifted.hi) = q11EdgeS004G005082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P05AtanShifted.lo) = q11EdgeS004G005082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082P05AtanValue_exact : atanI q11EdgeS004G005082P05AtanArgument = q11EdgeS004G005082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082P05AtanArgument q11EdgeS004G005082P05AtanMagnitude q11EdgeS004G005082P05AtanPositive q11EdgeS004G005082P05AtanValue
    q11EdgeS004G005082P05AtanMagnitude_exact q11EdgeS004G005082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P05AtanArgument = N3.frac (144714843953706941917) (65647797545000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65647797545000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65647797544999999999 rfl
  have hInt7 : (0 : Int) * 65647797545000000000 ≤ (144714843953706941917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144714843953706941917 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P05AtanPositive.lo = N3.frac (6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ef481f68be04a690
  have hBridge10 : q11EdgeS004G005082P05AtanPositive.hi = N3.frac (30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1c0206d40ca600e4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1258856363288 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2527378362819325760528532607358848391523883335079594551899458663043818095056964124722954154336271395923281323452762200345091147891595678741058604523367785721495552 rfl
  have hInt13 : (6141591704230361363954184743660258554407669513515072979823911296335251195267285708880954937711064211136259830790865273423485606038199146598996760471632857847474377 : Int) * 1099511627776 < ((1258856363288 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2836817020213811372596164018008628119189526216019939501538755648415718265688898544585486565744867056259274985765215755599941126906741907151498195476632214278504447 rfl
  have hBridge14 : (rdn q11EdgeS004G005082P05AtanPositive.lo) = N3.frac (1258856363288) 1099511627776 := root129_rdn_cert (1258856363288 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1258856363290 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12636893446586021981351669246308524990733104048310995845051630335994463065574409475022534120042251716842305532847302439296540889002886895116198058721459158923608063 rfl
  have hInt17 : (30707958521176200357656381380173946478612723237442624261272183748365730147424062797889585469454627362854078958157398748452136019869728658784080388254053808903992339 : Int) * 1099511627776 ≤ (1258856363290 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14184083468579663684271813880528857562833943707186674422139441221303218738154903871519669480363440544070476013242587340428620484988801034346585941278540841076391936 rfl
  have hBridge18 : (rup q11EdgeS004G005082P05AtanPositive.hi) = N3.frac (1258856363290) 1099511627776 := root129_rup_cert (1258856363290 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082P05AtanValue.lo = N3.frac (157357045411) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G005082P05AtanValue.hi = N3.frac (629428181645) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1258856363288 : Int) * 137438953472 = (157357045411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082P05AtanPositive.lo) = q11EdgeS004G005082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1258856363290 : Int) * 549755813888 = (629428181645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082P05AtanPositive.hi) = q11EdgeS004G005082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082P05 : EV := ⟨⟨((-70898828933 : Rat) / 549755813888), ((-70898828931 : Rat) / 549755813888)⟩, ⟨((211206524215 : Rat) / 549755813888), ((422413048431 : Rat) / 1099511627776)⟩, ⟨((157357045411 : Rat) / 137438953472), ((629428181645 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G005082P05AtU_exact : edge q11EdgeS004G005082P05U q11EdgeS004G005082Y = q11EdgeS004G005082P05 := by
  refine q11Edge082_exact q11EdgeS004G005082P05U q11EdgeS004G005082Y q11EdgeS004G005082P05LogArgument q11EdgeS004G005082P05AtanArgument q11EdgeS004G005082P05LogValue q11EdgeS004G005082P05AtanValue q11EdgeS004G005082P05
    q11EdgeS004G005082P05LogArgument_exact q11EdgeS004G005082P05AtanArgument_exact q11EdgeS004G005082P05LogValue_exact q11EdgeS004G005082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P05U = N3.frac (144714843953706941917) (108218060911327602500) := rfl
  have hBridge5 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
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
  have hInt17 : 0 < (108218060911327602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108218060911327602499 rfl
  have hInt18 : (0 : Int) * 108218060911327602500 ≤ (144714843953706941917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144714843953706941917 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082P05LogValue.lo = N3.frac (211206524215) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G005082P05LogValue.hi = N3.frac (422413048431) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (211206524215 : Int) * (549755813888 : Int) = (211206524215 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.lo) = N3.frac (211206524215) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (422413048431 : Int) * (1099511627776 : Int) = (422413048431 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.hi) = N3.frac (422413048431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082P05AtanValue.lo = N3.frac (157357045411) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G005082P05AtanValue.hi = N3.frac (629428181645) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((211206524215 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-338549289673 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.lo) - (1 : Rat)) = N3.frac (-338549289673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (59493508153688065110987243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (144714843953706941917 : Int) * (-338549289673 : Int) * (59493508153688065110987243520000 : Int) = (-48993107625666524081209418923141 : Int) * 108218060911327602500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.lo) - (1 : Rat))) = N3.frac (-48993107625666524081209418923141) (59493508153688065110987243520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (46479303245068800867958784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (157357045411 : Int) * (46479303245068800867958784 : Int) = (32281698310689685362484375 : Int) * 43287224364531041 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082P05AtanValue.lo) = N3.frac (32281698310689685362484375) (46479303245068800867958784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (59493508153688065110987243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (46479303245068800867958784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (59493508153688065110987243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-48993107625666524081209418923141 : Int) * 46479303245068800867958784 + (32281698310689685362484375 : Int) * 59493508153688065110987243520000) * (59493508153688065110987243520000 : Int) = (-7672533787983726817229418923141 : Int) * 59493508153688065110987243520000 * 46479303245068800867958784 := rfl
  have hBridge57 : ((q11EdgeS004G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P05AtanValue.lo)) = N3.frac (-7672533787983726817229418923141) (59493508153688065110987243520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((422413048431 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-677098579345 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.hi) - (1 : Rat)) = N3.frac (-677098579345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23797403261475226044394897408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (144714843953706941917 : Int) * (-677098579345 : Int) * (23797403261475226044394897408000 : Int) = (-19597243050237666663693026180873 : Int) * 108218060911327602500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.hi) - (1 : Rat))) = N3.frac (-19597243050237666663693026180873) (23797403261475226044394897408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (629428181645 : Int) * (185917212980275203471835136 : Int) = (129126793242963890817265625 : Int) * 43287224364531041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082P05AtanValue.hi) = N3.frac (129126793242963890817265625) (185917212980275203471835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23797403261475226044394897408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23797403261475226044394897408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19597243050237666663693026180873 : Int) * 185917212980275203471835136 + (129126793242963890817265625 : Int) * 23797403261475226044394897408000) * (23797403261475226044394897408000 : Int) = (-3069013515138288639083026180873 : Int) * 23797403261475226044394897408000 * 185917212980275203471835136 := rfl
  have hBridge77 : ((q11EdgeS004G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P05AtanValue.hi)) = N3.frac (-3069013515138288639083026180873) (23797403261475226044394897408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (59493508153688065110987243520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-141797657866 : Int) * 59493508153688065110987243520000 ≤ (-7672533787983726817229418923141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32394860884478431522007583555584 rfl
  have hInt80 : (-7672533787983726817229418923141 : Int) * 1099511627776 < ((-141797657866 : Int)+1) * 59493508153688065110987243520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27098647269209633588979659964415 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P05AtanValue.lo))) = N3.frac (-141797657866) 1099511627776 := root129_rdn_cert (-141797657866 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23797403261475226044394897408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-141797657862 : Int)-1) * 23797403261475226044394897408000 < (-3069013515138288639083026180873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2261071992588623378872692375551 rfl
  have hInt84 : (-3069013515138288639083026180873 : Int) * 1099511627776 ≤ (-141797657862 : Int) * 23797403261475226044394897408000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21536331268886602665522205032448 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P05AtanValue.hi))) = N3.frac (-141797657862) 1099511627776 := root129_rup_cert (-141797657862 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082P05.g.lo = N3.frac (-70898828933) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-141797657866 : Int) * 549755813888 = (-70898828933 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P05AtanValue.lo))) = q11EdgeS004G005082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082P05.g.hi = N3.frac (-70898828931) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-141797657862 : Int) * 549755813888 = (-70898828931 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P05AtanValue.hi))) = q11EdgeS004G005082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082P05.l.lo = N3.frac (211206524215) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (211206524215 : Int) * 549755813888 = (211206524215 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.lo) = q11EdgeS004G005082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082P05.l.hi = N3.frac (422413048431) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (422413048431 : Int) * 1099511627776 = (422413048431 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P05LogValue.hi) = q11EdgeS004G005082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082P05.a.lo = N3.frac (157357045411) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (157357045411 : Int) * 137438953472 = (157357045411 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G005082P05AtanValue.lo = q11EdgeS004G005082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082P05.a.hi = N3.frac (629428181645) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (629428181645 : Int) * 549755813888 = (629428181645 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G005082P05AtanValue.hi = q11EdgeS004G005082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082P05_exact : edge (q11EdgeS004G005082X - pinnedEdge 5) q11EdgeS004G005082Y = q11EdgeS004G005082P05 := by
  rw [q11EdgeS004G005082P05U_exact]
  exact q11EdgeS004G005082P05AtU_exact

end Li2Lean.P0.Q11Data
end
