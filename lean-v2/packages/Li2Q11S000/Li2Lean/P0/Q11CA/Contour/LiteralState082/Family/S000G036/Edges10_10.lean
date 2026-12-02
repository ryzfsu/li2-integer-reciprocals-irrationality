/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G036.Coordinates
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
def q11EdgeS000G036082F01U : Rat := ((781491685906918737701 : Rat) / 200156827609215245000)
def q11EdgeS000G036082F01LogArgument : Rat := ((610893739074735264051456629163175238765401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082F01AtanArgument : Rat := ((781491685906918737701 : Rat) / 12825128970000000000)
theorem q11EdgeS000G036082F01U_exact : q11EdgeS000G036082X + frequencyEdge 1 = q11EdgeS000G036082F01U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 2 + (3 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (781491685906918737701 : Int) * 200156827609215245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G036082X + frequencyEdge 1) = N3.frac (781491685906918737701) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082F01U = N3.frac (781491685906918737701) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (781491685906918737701 : Int) * 200156827609215245000 = (781491685906918737701 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X + frequencyEdge 1) = q11EdgeS000G036082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082F01LogArgument_exact : q11EdgeS000G036082F01U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082F01LogArgument := by
  have hBridge1 : q11EdgeS000G036082F01U = N3.frac (781491685906918737701) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (781491685906918737701 : Int) * (781491685906918737701 : Int) * (40062755638585110169598444740410025000000 : Int) = (610729255141638130790556629163175238765401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082F01U * q11EdgeS000G036082F01U) = N3.frac (610729255141638130790556629163175238765401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01U ^ 2) = (q11EdgeS000G036082F01U * q11EdgeS000G036082F01U) := pow_two q11EdgeS000G036082F01U
  have hBridge8 : (q11EdgeS000G036082F01U ^ 2) = N3.frac (610729255141638130790556629163175238765401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((610729255141638130790556629163175238765401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (610893739074735264051456629163175238765401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082F01U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (610893739074735264051456629163175238765401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082F01LogArgument = N3.frac (610893739074735264051456629163175238765401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (610893739074735264051456629163175238765401 : Int) * 40062755638585110169598444740410025000000 = (610893739074735264051456629163175238765401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082F01U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082F01AtanArgument_exact : q11EdgeS000G036082F01U / q11EdgeS000G036082Y = q11EdgeS000G036082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G036082F01U = N3.frac (781491685906918737701) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (781491685906918737701 : Int) * 40031365521843049 * (12825128970000000000 : Int) = (781491685906918737701 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082F01U / q11EdgeS000G036082Y) = N3.frac (781491685906918737701) (12825128970000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082F01AtanArgument = N3.frac (781491685906918737701) (12825128970000000000) := rfl
  have hInt10 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781491685906918737701 : Int) * 12825128970000000000 = (781491685906918737701 : Int) * 12825128970000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082F01U / q11EdgeS000G036082Y) = q11EdgeS000G036082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082F01LogK : Int := 4
def q11EdgeS000G036082F01LogDown : Rat := ((523931734367 : Rat) / 549755813888)
def q11EdgeS000G036082F01LogUp : Rat := ((1047863468735 : Rat) / 1099511627776)
def q11EdgeS000G036082F01LogY : Rat := ((-25824079521 : Rat) / 1073687548255)
theorem q11EdgeS000G036082F01LogK_exact : logRed q11EdgeS000G036082F01LogArgument = q11EdgeS000G036082F01LogK := by
  have hBridge1 : q11EdgeS000G036082F01LogArgument = N3.frac (610893739074735264051456629163175238765401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11263106636650622215526229935857890605399 : Int) * 610893739074735264051456629163175238765401 + (171744584644451680475793004548817599869889 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082F01LogArgument.num = (610893739074735264051456629163175238765401 : Int) ∧ q11EdgeS000G036082F01LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (-11263106636650622215526229935857890605399) (171744584644451680475793004548817599869889) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 610893739074735264051456629163175238765401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (610893739074735264051456629163175238765401 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 610893739074735264051456629163175238765401 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (641004090217361762713575115846560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (610893739074735264051456629163175238765401 : Int) * 1 * (641004090217361762713575115846560400000000 : Int) = (610893739074735264051456629163175238765401 : Int) * 40062755638585110169598444740410025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082F01LogArgument / pow2z (4 : Int)) = N3.frac (610893739074735264051456629163175238765401) (641004090217361762713575115846560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (641004090217361762713575115846560400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641004090217361762713575115846560399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (610893739074735264051456629163175238765401 : Int) * 3 ≤ (4 : Int) * 641004090217361762713575115846560400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731335143645241258699930575896715883703797 rfl
  have hBridge42 : (q11EdgeS000G036082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (641004090217361762713575115846560400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641004090217361762713575115846560399999999 rfl
  have hInt45 : (2 : Int) * 641004090217361762713575115846560400000000 ≤ (610893739074735264051456629163175238765401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550673036789482266727219655796404916296203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G036082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 610893739074735264051456629163175238765401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G036082F01LogDown_exact : rdn (q11EdgeS000G036082F01LogArgument / pow2z q11EdgeS000G036082F01LogK) = q11EdgeS000G036082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F01LogArgument = N3.frac (610893739074735264051456629163175238765401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (641004090217361762713575115846560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610893739074735264051456629163175238765401 : Int) * 1 * (641004090217361762713575115846560400000000 : Int) = (610893739074735264051456629163175238765401 : Int) * 40062755638585110169598444740410025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F01LogArgument / pow2z q11EdgeS000G036082F01LogK) = N3.frac (610893739074735264051456629163175238765401) (641004090217361762713575115846560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (641004090217361762713575115846560400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047863468734 : Int) * 641004090217361762713575115846560400000000 ≤ (610893739074735264051456629163175238765401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382613586302809553826127844840976499378176 rfl
  have hInt18 : (610893739074735264051456629163175238765401 : Int) * 1099511627776 < ((1047863468734 : Int)+1) * 641004090217361762713575115846560400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258390503914552208887447271005583900621823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082F01LogArgument / pow2z q11EdgeS000G036082F01LogK)) = N3.frac (1047863468734) 1099511627776 := root129_rdn_cert (1047863468734 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F01LogDown = N3.frac (523931734367) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047863468734 : Int) * 549755813888 = (523931734367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082F01LogArgument / pow2z q11EdgeS000G036082F01LogK)) = q11EdgeS000G036082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F01LogUp_exact : rup (q11EdgeS000G036082F01LogArgument / pow2z q11EdgeS000G036082F01LogK) = q11EdgeS000G036082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F01LogArgument = N3.frac (610893739074735264051456629163175238765401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (641004090217361762713575115846560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610893739074735264051456629163175238765401 : Int) * 1 * (641004090217361762713575115846560400000000 : Int) = (610893739074735264051456629163175238765401 : Int) * 40062755638585110169598444740410025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F01LogArgument / pow2z q11EdgeS000G036082F01LogK) = N3.frac (610893739074735264051456629163175238765401) (641004090217361762713575115846560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (641004090217361762713575115846560400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047863468735 : Int)-1) * 641004090217361762713575115846560400000000 < (610893739074735264051456629163175238765401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382613586302809553826127844840976499378175 rfl
  have hInt18 : (610893739074735264051456629163175238765401 : Int) * 1099511627776 ≤ (1047863468735 : Int) * 641004090217361762713575115846560400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258390503914552208887447271005583900621824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082F01LogArgument / pow2z q11EdgeS000G036082F01LogK)) = N3.frac (1047863468735) 1099511627776 := root129_rup_cert (1047863468735 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F01LogUp = N3.frac (1047863468735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047863468735 : Int) * 1099511627776 = (1047863468735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082F01LogArgument / pow2z q11EdgeS000G036082F01LogK)) = q11EdgeS000G036082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F01LogY_exact : logCoordinate q11EdgeS000G036082F01LogDown = q11EdgeS000G036082F01LogY := by
  have hBridge1 : q11EdgeS000G036082F01LogDown = N3.frac (523931734367) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523931734367 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25824079521 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082F01LogDown - (1 : Rat)) = N3.frac (-25824079521) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523931734367 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073687548255 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082F01LogDown + (1 : Rat)) = N3.frac (1073687548255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25824079521 : Int) * 549755813888 * (1073687548255 : Int) = (-25824079521 : Int) * 549755813888 * (1073687548255 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082F01LogDown - (1 : Rat)) / (q11EdgeS000G036082F01LogDown + (1 : Rat))) = N3.frac (-25824079521) (1073687548255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082F01LogDown = ((q11EdgeS000G036082F01LogDown - (1 : Rat)) / (q11EdgeS000G036082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082F01LogDown = N3.frac (-25824079521) (1073687548255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt23 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25824079521 : Int) * 1073687548255 = (-25824079521 : Int) * 1073687548255 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082F01LogDown = q11EdgeS000G036082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082F01LogH0 : Rat := ((22400391888905797799347376393845539649014143817319032250346308909084981581542534581281685860473210067834720376358610988676 : Rat) / 22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875)
def q11EdgeS000G036082F01LogH1 : Rat := ((19434205647531757132399495842796753492446895995226363645803301186016294174682708805409407744939883 : Rat) / 58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625)
def q11EdgeS000G036082F01LogH2 : Rat := ((3371861103919247989812818574136686045298508588488672824567950955755608096 : Rat) / 16852338910074000895770594088661204569769357816810468381245849837490796875)
def q11EdgeS000G036082F01LogH3 : Rat := ((2089304616869997878160942926283653015564991344081 : Rat) / 14618551812597554908597574722044122216861724756875)
def q11EdgeS000G036082F01LogH4 : Rat := ((12686856411804124873300244 : Rat) / 114127690176505462400957475)
def q11EdgeS000G036082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F01LogP1 : Rat := ((666883083106931589441 : Rat) / 1152804951277832953545025)
def q11EdgeS000G036082F01LogP2 : Rat := ((444733046534206625084443018026378582692481 : Rat) / 1328959255690686809872506792913102019714702250625)
def q11EdgeS000G036082F01LogP3 : Rat := ((296584945232270190638179425995447797310887846911430846649693121 : Rat) / 1532030810006727354160963098969200415433577983346406216476895439771890625)
def q11EdgeS000G036082F01LogP4 : Rat := ((197787482679596795419745419524719175196482263412522674040177152720180058163413935361 : Rat) / 1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625)
def q11EdgeS000G036082F01LogP5 : Rat := ((131901126249328342020903647523016604729604798772291613569983695670763205536719453353832077385960564123201 : Rat) / 2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625)
def q11EdgeS000G036082F01LogP6 : Rat := ((87962629738428708485077361377079123899021817751632325393097470897645240337820078960259808267473884121991150248921883474720641 : Rat) / 2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625)
theorem q11EdgeS000G036082F01LogH6_exact : hsum (q11EdgeS000G036082F01LogY ^ 2) 6 0 = q11EdgeS000G036082F01LogH6 := by
  have hBridge1 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt2 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge6 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge8 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082F01LogH5_exact : hsum (q11EdgeS000G036082F01LogY ^ 2) 5 1 = q11EdgeS000G036082F01LogH5 := by
  have hBridge1 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt2 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge6 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge8 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (666883083106931589441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1152804951277832953545025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH6)) = q11EdgeS000G036082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 5 0 q11EdgeS000G036082F01LogH6 q11EdgeS000G036082F01LogH5 q11EdgeS000G036082F01LogH6_exact hBridge32
theorem q11EdgeS000G036082F01LogH4_exact : hsum (q11EdgeS000G036082F01LogY ^ 2) 4 2 = q11EdgeS000G036082F01LogH4 := by
  have hBridge1 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt2 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge6 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge8 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F01LogH4 = N3.frac (12686856411804124873300244) (114127690176505462400957475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12680854464056162488995275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (666883083106931589441 : Int) * (1 : Int) * (12680854464056162488995275 : Int) = (666883083106931589441 : Int) * 1152804951277832953545025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH5) = N3.frac (666883083106931589441) (12680854464056162488995275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12680854464056162488995275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114127690176505462400957475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12680854464056162488995275 + (666883083106931589441 : Int) * 9) * (114127690176505462400957475 : Int) = (12686856411804124873300244 : Int) * 9 * 12680854464056162488995275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH5)) = N3.frac (12686856411804124873300244) (114127690176505462400957475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114127690176505462400957475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114127690176505462400957475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12686856411804124873300244 : Int) * 114127690176505462400957475 = (12686856411804124873300244 : Int) * 114127690176505462400957475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH5)) = q11EdgeS000G036082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 4 1 q11EdgeS000G036082F01LogH5 q11EdgeS000G036082F01LogH4 q11EdgeS000G036082F01LogH5_exact hBridge32
theorem q11EdgeS000G036082F01LogH3_exact : hsum (q11EdgeS000G036082F01LogY ^ 2) 3 3 = q11EdgeS000G036082F01LogH3 := by
  have hBridge1 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt2 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge6 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge8 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F01LogH3 = N3.frac (2089304616869997878160942926283653015564991344081) (14618551812597554908597574722044122216861724756875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F01LogH4 = N3.frac (12686856411804124873300244) (114127690176505462400957475) := rfl
  have hInt19 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114127690176505462400957475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14618551812597554908597574722044122216861724756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (666883083106931589441 : Int) * (12686856411804124873300244 : Int) * (14618551812597554908597574722044122216861724756875 : Int) = (940072213204319789860823134492698870459235956 : Int) * 1152804951277832953545025 * 114127690176505462400957475 := rfl
  have hBridge23 : ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH4) = N3.frac (940072213204319789860823134492698870459235956) (14618551812597554908597574722044122216861724756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14618551812597554908597574722044122216861724756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14618551812597554908597574722044122216861724756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14618551812597554908597574722044122216861724756875 + (940072213204319789860823134492698870459235956 : Int) * 7) * (14618551812597554908597574722044122216861724756875 : Int) = (2089304616869997878160942926283653015564991344081 : Int) * 7 * 14618551812597554908597574722044122216861724756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH4)) = N3.frac (2089304616869997878160942926283653015564991344081) (14618551812597554908597574722044122216861724756875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14618551812597554908597574722044122216861724756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14618551812597554908597574722044122216861724756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2089304616869997878160942926283653015564991344081 : Int) * 14618551812597554908597574722044122216861724756875 = (2089304616869997878160942926283653015564991344081 : Int) * 14618551812597554908597574722044122216861724756875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH4)) = q11EdgeS000G036082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 3 2 q11EdgeS000G036082F01LogH4 q11EdgeS000G036082F01LogH3 q11EdgeS000G036082F01LogH4_exact hBridge32
theorem q11EdgeS000G036082F01LogH2_exact : hsum (q11EdgeS000G036082F01LogY ^ 2) 2 4 = q11EdgeS000G036082F01LogH2 := by
  have hBridge1 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt2 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge6 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge8 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F01LogH2 = N3.frac (3371861103919247989812818574136686045298508588488672824567950955755608096) (16852338910074000895770594088661204569769357816810468381245849837490796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F01LogH3 = N3.frac (2089304616869997878160942926283653015564991344081) (14618551812597554908597574722044122216861724756875) := rfl
  have hInt19 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14618551812597554908597574722044122216861724756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16852338910074000895770594088661204569769357816810468381245849837490796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (666883083106931589441 : Int) * (2089304616869997878160942926283653015564991344081 : Int) * (16852338910074000895770594088661204569769357816810468381245849837490796875 : Int) = (1393321904447810658699756404445131344637025126579148318780988257448721 : Int) * 1152804951277832953545025 * 14618551812597554908597574722044122216861724756875 := rfl
  have hBridge23 : ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH3) = N3.frac (1393321904447810658699756404445131344637025126579148318780988257448721) (16852338910074000895770594088661204569769357816810468381245849837490796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16852338910074000895770594088661204569769357816810468381245849837490796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16852338910074000895770594088661204569769357816810468381245849837490796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16852338910074000895770594088661204569769357816810468381245849837490796875 + (1393321904447810658699756404445131344637025126579148318780988257448721 : Int) * 5) * (16852338910074000895770594088661204569769357816810468381245849837490796875 : Int) = (3371861103919247989812818574136686045298508588488672824567950955755608096 : Int) * 5 * 16852338910074000895770594088661204569769357816810468381245849837490796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH3)) = N3.frac (3371861103919247989812818574136686045298508588488672824567950955755608096) (16852338910074000895770594088661204569769357816810468381245849837490796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16852338910074000895770594088661204569769357816810468381245849837490796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16852338910074000895770594088661204569769357816810468381245849837490796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3371861103919247989812818574136686045298508588488672824567950955755608096 : Int) * 16852338910074000895770594088661204569769357816810468381245849837490796875 = (3371861103919247989812818574136686045298508588488672824567950955755608096 : Int) * 16852338910074000895770594088661204569769357816810468381245849837490796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH3)) = q11EdgeS000G036082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 2 3 q11EdgeS000G036082F01LogH3 q11EdgeS000G036082F01LogH2 q11EdgeS000G036082F01LogH3_exact hBridge32
theorem q11EdgeS000G036082F01LogH1_exact : hsum (q11EdgeS000G036082F01LogY ^ 2) 1 5 = q11EdgeS000G036082F01LogH1 := by
  have hBridge1 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt2 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge6 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge8 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F01LogH1 = N3.frac (19434205647531757132399495842796753492446895995226363645803301186016294174682708805409407744939883) (58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F01LogH2 = N3.frac (3371861103919247989812818574136686045298508588488672824567950955755608096) (16852338910074000895770594088661204569769357816810468381245849837490796875) := rfl
  have hInt19 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16852338910074000895770594088661204569769357816810468381245849837490796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19427459736145387102550382957479641294088394944638347210325800956643725863268485638782843441796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (666883083106931589441 : Int) * (3371861103919247989812818574136686045298508588488672824567950955755608096 : Int) * (19427459736145387102550382957479641294088394944638347210325800956643725863268485638782843441796875 : Int) = (2248637128790009949704295105704066119500350196005478492500076457522770471407722208854767714336 : Int) * 1152804951277832953545025 * 16852338910074000895770594088661204569769357816810468381245849837490796875 := rfl
  have hBridge23 : ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH2) = N3.frac (2248637128790009949704295105704066119500350196005478492500076457522770471407722208854767714336) (19427459736145387102550382957479641294088394944638347210325800956643725863268485638782843441796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19427459736145387102550382957479641294088394944638347210325800956643725863268485638782843441796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19427459736145387102550382957479641294088394944638347210325800956643725863268485638782843441796875 + (2248637128790009949704295105704066119500350196005478492500076457522770471407722208854767714336 : Int) * 3) * (58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625 : Int) = (19434205647531757132399495842796753492446895995226363645803301186016294174682708805409407744939883 : Int) * 3 * 19427459736145387102550382957479641294088394944638347210325800956643725863268485638782843441796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH2)) = N3.frac (19434205647531757132399495842796753492446895995226363645803301186016294174682708805409407744939883) (58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19434205647531757132399495842796753492446895995226363645803301186016294174682708805409407744939883 : Int) * 58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625 = (19434205647531757132399495842796753492446895995226363645803301186016294174682708805409407744939883 : Int) * 58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH2)) = q11EdgeS000G036082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 1 4 q11EdgeS000G036082F01LogH2 q11EdgeS000G036082F01LogH1 q11EdgeS000G036082F01LogH2_exact hBridge32
theorem q11EdgeS000G036082F01LogH0_exact : hsum (q11EdgeS000G036082F01LogY ^ 2) 0 6 = q11EdgeS000G036082F01LogH0 := by
  have hBridge1 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt2 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge6 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge8 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F01LogH0 = N3.frac (22400391888905797799347376393845539649014143817319032250346308909084981581542534581281685860473210067834720376358610988676) (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F01LogH1 = N3.frac (19434205647531757132399495842796753492446895995226363645803301186016294174682708805409407744939883) (58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625) := rfl
  have hInt19 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (666883083106931589441 : Int) * (19434205647531757132399495842796753492446895995226363645803301186016294174682708805409407744939883 : Int) * (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 : Int) = (4320114326653373345425214794660349560030443978912975016016266039913503097504302711322041422857127057866722071394191801 : Int) * 1152804951277832953545025 * 58282379208436161307651148872438923882265184833915041630977402869931177589805456916348530325390625 := rfl
  have hBridge23 : ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH1) = N3.frac (4320114326653373345425214794660349560030443978912975016016266039913503097504302711322041422857127057866722071394191801) (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 + (4320114326653373345425214794660349560030443978912975016016266039913503097504302711322041422857127057866722071394191801 : Int) * 1) * (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 : Int) = (22400391888905797799347376393845539649014143817319032250346308909084981581542534581281685860473210067834720376358610988676 : Int) * 1 * 22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH1)) = N3.frac (22400391888905797799347376393845539649014143817319032250346308909084981581542534581281685860473210067834720376358610988676) (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22400391888905797799347376393845539649014143817319032250346308909084981581542534581281685860473210067834720376358610988676 : Int) * 22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 = (22400391888905797799347376393845539649014143817319032250346308909084981581542534581281685860473210067834720376358610988676 : Int) * 22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F01LogY ^ 2) * q11EdgeS000G036082F01LogH1)) = q11EdgeS000G036082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 0 5 q11EdgeS000G036082F01LogH1 q11EdgeS000G036082F01LogH0 q11EdgeS000G036082F01LogH1_exact hBridge32
theorem q11EdgeS000G036082F01LogP0_exact : (q11EdgeS000G036082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F01LogP0 := by
  have hBridge1 : q11EdgeS000G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082F01LogP1_exact : (q11EdgeS000G036082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F01LogP1 := by
  have hBridge1 : q11EdgeS000G036082F01LogP1 = N3.frac (666883083106931589441) (1152804951277832953545025) := rfl
  have hBridge2 : q11EdgeS000G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt4 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge8 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge10 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (666883083106931589441 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1 * 1152804951277832953545025 := rfl
  have hBridge15 : (q11EdgeS000G036082F01LogP0 * (q11EdgeS000G036082F01LogY ^ 2)) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (666883083106931589441 : Int) * 1152804951277832953545025 = (666883083106931589441 : Int) * 1152804951277832953545025 := rfl
  have hBridge19 : (q11EdgeS000G036082F01LogP0 * (q11EdgeS000G036082F01LogY ^ 2)) = q11EdgeS000G036082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 0 q11EdgeS000G036082F01LogP0 q11EdgeS000G036082F01LogP1 q11EdgeS000G036082F01LogP0_exact hBridge19
theorem q11EdgeS000G036082F01LogP2_exact : (q11EdgeS000G036082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F01LogP2 := by
  have hBridge1 : q11EdgeS000G036082F01LogP2 = N3.frac (444733046534206625084443018026378582692481) (1328959255690686809872506792913102019714702250625) := rfl
  have hBridge2 : q11EdgeS000G036082F01LogP1 = N3.frac (666883083106931589441) (1152804951277832953545025) := rfl
  have hBridge3 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt4 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge8 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge10 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge9.trans hBridge8
  have hInt11 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1328959255690686809872506792913102019714702250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (666883083106931589441 : Int) * (666883083106931589441 : Int) * (1328959255690686809872506792913102019714702250625 : Int) = (444733046534206625084443018026378582692481 : Int) * 1152804951277832953545025 * 1152804951277832953545025 := rfl
  have hBridge15 : (q11EdgeS000G036082F01LogP1 * (q11EdgeS000G036082F01LogY ^ 2)) = N3.frac (444733046534206625084443018026378582692481) (1328959255690686809872506792913102019714702250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1328959255690686809872506792913102019714702250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1328959255690686809872506792913102019714702250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (444733046534206625084443018026378582692481 : Int) * 1328959255690686809872506792913102019714702250625 = (444733046534206625084443018026378582692481 : Int) * 1328959255690686809872506792913102019714702250625 := rfl
  have hBridge19 : (q11EdgeS000G036082F01LogP1 * (q11EdgeS000G036082F01LogY ^ 2)) = q11EdgeS000G036082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 1 q11EdgeS000G036082F01LogP1 q11EdgeS000G036082F01LogP2 q11EdgeS000G036082F01LogP1_exact hBridge19
theorem q11EdgeS000G036082F01LogP3_exact : (q11EdgeS000G036082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F01LogP3 := by
  have hBridge1 : q11EdgeS000G036082F01LogP3 = N3.frac (296584945232270190638179425995447797310887846911430846649693121) (1532030810006727354160963098969200415433577983346406216476895439771890625) := rfl
  have hBridge2 : q11EdgeS000G036082F01LogP2 = N3.frac (444733046534206625084443018026378582692481) (1328959255690686809872506792913102019714702250625) := rfl
  have hBridge3 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt4 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge8 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge10 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge9.trans hBridge8
  have hInt11 : (1328959255690686809872506792913102019714702250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1532030810006727354160963098969200415433577983346406216476895439771890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (444733046534206625084443018026378582692481 : Int) * (666883083106931589441 : Int) * (1532030810006727354160963098969200415433577983346406216476895439771890625 : Int) = (296584945232270190638179425995447797310887846911430846649693121 : Int) * 1328959255690686809872506792913102019714702250625 * 1152804951277832953545025 := rfl
  have hBridge15 : (q11EdgeS000G036082F01LogP2 * (q11EdgeS000G036082F01LogY ^ 2)) = N3.frac (296584945232270190638179425995447797310887846911430846649693121) (1532030810006727354160963098969200415433577983346406216476895439771890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532030810006727354160963098969200415433577983346406216476895439771890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1532030810006727354160963098969200415433577983346406216476895439771890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296584945232270190638179425995447797310887846911430846649693121 : Int) * 1532030810006727354160963098969200415433577983346406216476895439771890625 = (296584945232270190638179425995447797310887846911430846649693121 : Int) * 1532030810006727354160963098969200415433577983346406216476895439771890625 := rfl
  have hBridge19 : (q11EdgeS000G036082F01LogP2 * (q11EdgeS000G036082F01LogY ^ 2)) = q11EdgeS000G036082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 2 q11EdgeS000G036082F01LogP2 q11EdgeS000G036082F01LogP3 q11EdgeS000G036082F01LogP2_exact hBridge19
theorem q11EdgeS000G036082F01LogP4_exact : (q11EdgeS000G036082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F01LogP4 := by
  have hBridge1 : q11EdgeS000G036082F01LogP4 = N3.frac (197787482679596795419745419524719175196482263412522674040177152720180058163413935361) (1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625) := rfl
  have hBridge2 : q11EdgeS000G036082F01LogP3 = N3.frac (296584945232270190638179425995447797310887846911430846649693121) (1532030810006727354160963098969200415433577983346406216476895439771890625) := rfl
  have hBridge3 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt4 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge8 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge10 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge9.trans hBridge8
  have hInt11 : (1532030810006727354160963098969200415433577983346406216476895439771890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (296584945232270190638179425995447797310887846911430846649693121 : Int) * (666883083106931589441 : Int) * (1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625 : Int) = (197787482679596795419745419524719175196482263412522674040177152720180058163413935361 : Int) * 1532030810006727354160963098969200415433577983346406216476895439771890625 * 1152804951277832953545025 := rfl
  have hBridge15 : (q11EdgeS000G036082F01LogP3 * (q11EdgeS000G036082F01LogY ^ 2)) = N3.frac (197787482679596795419745419524719175196482263412522674040177152720180058163413935361) (1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197787482679596795419745419524719175196482263412522674040177152720180058163413935361 : Int) * 1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625 = (197787482679596795419745419524719175196482263412522674040177152720180058163413935361 : Int) * 1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625 := rfl
  have hBridge19 : (q11EdgeS000G036082F01LogP3 * (q11EdgeS000G036082F01LogY ^ 2)) = q11EdgeS000G036082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 3 q11EdgeS000G036082F01LogP3 q11EdgeS000G036082F01LogP4 q11EdgeS000G036082F01LogP3_exact hBridge19
theorem q11EdgeS000G036082F01LogP5_exact : (q11EdgeS000G036082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F01LogP5 := by
  have hBridge1 : q11EdgeS000G036082F01LogP5 = N3.frac (131901126249328342020903647523016604729604798772291613569983695670763205536719453353832077385960564123201) (2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625) := rfl
  have hBridge2 : q11EdgeS000G036082F01LogP4 = N3.frac (197787482679596795419745419524719175196482263412522674040177152720180058163413935361) (1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625) := rfl
  have hBridge3 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt4 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge8 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge10 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge9.trans hBridge8
  have hInt11 : (1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197787482679596795419745419524719175196482263412522674040177152720180058163413935361 : Int) * (666883083106931589441 : Int) * (2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625 : Int) = (131901126249328342020903647523016604729604798772291613569983695670763205536719453353832077385960564123201 : Int) * 1766132703285944282050034814316331026735308631330758837302345541513065987569862330798440312890625 * 1152804951277832953545025 := rfl
  have hBridge15 : (q11EdgeS000G036082F01LogP4 * (q11EdgeS000G036082F01LogY ^ 2)) = N3.frac (131901126249328342020903647523016604729604798772291613569983695670763205536719453353832077385960564123201) (2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131901126249328342020903647523016604729604798772291613569983695670763205536719453353832077385960564123201 : Int) * 2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625 = (131901126249328342020903647523016604729604798772291613569983695670763205536719453353832077385960564123201 : Int) * 2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625 := rfl
  have hBridge19 : (q11EdgeS000G036082F01LogP4 * (q11EdgeS000G036082F01LogY ^ 2)) = q11EdgeS000G036082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 4 q11EdgeS000G036082F01LogP4 q11EdgeS000G036082F01LogP5 q11EdgeS000G036082F01LogP4_exact hBridge19
theorem q11EdgeS000G036082F01LogP6_exact : (q11EdgeS000G036082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F01LogP6 := by
  have hBridge1 : q11EdgeS000G036082F01LogP6 = N3.frac (87962629738428708485077361377079123899021817751632325393097470897645240337820078960259808267473884121991150248921883474720641) (2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625) := rfl
  have hBridge2 : q11EdgeS000G036082F01LogP5 = N3.frac (131901126249328342020903647523016604729604798772291613569983695670763205536719453353832077385960564123201) (2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625) := rfl
  have hBridge3 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hInt4 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge8 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge10 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge9.trans hBridge8
  have hInt11 : (2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131901126249328342020903647523016604729604798772291613569983695670763205536719453353832077385960564123201 : Int) * (666883083106931589441 : Int) * (2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625 : Int) = (87962629738428708485077361377079123899021817751632325393097470897645240337820078960259808267473884121991150248921883474720641 : Int) * 2036006524961740402363813743550079936314010306667283570484572058458642552585911843506396710822759358252441241298837890625 * 1152804951277832953545025 := rfl
  have hBridge15 : (q11EdgeS000G036082F01LogP5 * (q11EdgeS000G036082F01LogY ^ 2)) = N3.frac (87962629738428708485077361377079123899021817751632325393097470897645240337820078960259808267473884121991150248921883474720641) (2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87962629738428708485077361377079123899021817751632325393097470897645240337820078960259808267473884121991150248921883474720641 : Int) * 2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625 = (87962629738428708485077361377079123899021817751632325393097470897645240337820078960259808267473884121991150248921883474720641 : Int) * 2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625 := rfl
  have hBridge19 : (q11EdgeS000G036082F01LogP5 * (q11EdgeS000G036082F01LogY ^ 2)) = q11EdgeS000G036082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01LogY ^ 2) 5 q11EdgeS000G036082F01LogP5 q11EdgeS000G036082F01LogP6 q11EdgeS000G036082F01LogP5_exact hBridge19
def q11EdgeS000G036082F01LogPositive : QI := ⟨((748898237105 : Rat) / 274877906944), ((1497796474211 : Rat) / 549755813888)⟩
theorem q11EdgeS000G036082F01LogPositive_exact : logPos q11EdgeS000G036082F01LogArgument q11EdgeS000G036082F01LogK = q11EdgeS000G036082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082F01LogArgument q11EdgeS000G036082F01LogK q11EdgeS000G036082F01LogDown q11EdgeS000G036082F01LogUp q11EdgeS000G036082F01LogY q11EdgeS000G036082F01LogH0 q11EdgeS000G036082F01LogP6 q11EdgeS000G036082F01LogPositive
    q11EdgeS000G036082F01LogDown_exact q11EdgeS000G036082F01LogUp_exact q11EdgeS000G036082F01LogY_exact q11EdgeS000G036082F01LogH0_exact q11EdgeS000G036082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F01LogDown = N3.frac (523931734367) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082F01LogUp = N3.frac (1047863468735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082F01LogY = N3.frac (-25824079521) (1073687548255) := rfl
  have hBridge7 : q11EdgeS000G036082F01LogH0 = N3.frac (22400391888905797799347376393845539649014143817319032250346308909084981581542534581281685860473210067834720376358610988676) (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875) := rfl
  have hBridge8 : q11EdgeS000G036082F01LogP6 = N3.frac (87962629738428708485077361377079123899021817751632325393097470897645240337820078960259808267473884121991150248921883474720641) (2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523931734367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523931734366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073687548255 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073687548254 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25824079521 : Int) * 1 < (0 : Int) * 1073687548255 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25824079520 rfl
  have hBridge16 : q11EdgeS000G036082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082F01LogY) = N3.frac (25824079521) (1073687548255) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25824079521) (1073687548255))
  have hInt18 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25824079521 : Int) * (22400391888905797799347376393845539649014143817319032250346308909084981581542534581281685860473210067834720376358610988676 : Int) * (24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 : Int) = (-578469501440666720048293449897385430887299679192177185859706661057041323708574758870910693761801487481901623283883818584673454504196 : Int) * 1073687548255 * 22396071774579144426001951179050879299454113373340119275330292643045068078445030278570363819050352940776853654287216796875 := rfl
  have hBridge22 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0) = N3.frac (-578469501440666720048293449897385430887299679192177185859706661057041323708574758870910693761801487481901623283883818584673454504196) (24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-578469501440666720048293449897385430887299679192177185859706661057041323708574758870910693761801487481901623283883818584673454504196 : Int) * (24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 : Int) = (-1156939002881333440096586899794770861774599358384354371719413322114082647417149517741821387523602974963803246567767637169346909008392 : Int) * 1 * 24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) = N3.frac (-1156939002881333440096586899794770861774599358384354371719413322114082647417149517741821387523602974963803246567767637169346909008392) (24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2520071803377119886625602767572659662179814404779398428983313676062913102454994330996213061915456022447725598179743161102145716579311476842401343323974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25824079521 : Int) * (87962629738428708485077361377079123899021817751632325393097470897645240337820078960259808267473884121991150248921883474720641 : Int) * (2520071803377119886625602767572659662179814404779398428983313676062913102454994330996213061915456022447725598179743161102145716579311476842401343323974609375 : Int) = (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961 : Int) * 1073687548255 * 2347118402809869127688799591081795582539396769861628545838922588374833087306524200961534659308784946739445130233721079619474958534533886962890625 := rfl
  have hBridge32 : ((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) = N3.frac (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961) (2520071803377119886625602767572659662179814404779398428983313676062913102454994330996213061915456022447725598179743161102145716579311476842401343323974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073687548255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25824079521 : Int) * (-25824079521 : Int) * (1152804951277832953545025 : Int) = (666883083106931589441 : Int) * 1073687548255 * 1073687548255 := rfl
  have hBridge37 : (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) = N3.frac (666883083106931589441) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082F01LogY ^ 2) = (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogY) := pow_two q11EdgeS000G036082F01LogY
  have hBridge39 : (q11EdgeS000G036082F01LogY ^ 2) = N3.frac (666883083106931589441) (1152804951277832953545025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1152804951277832953545025 - (666883083106931589441 : Int) * 1) * (1152804951277832953545025 : Int) = (1152138068194726021955584 : Int) * 1 * 1152804951277832953545025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2)) = N3.frac (1152138068194726021955584) (1152804951277832953545025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2520071803377119886625602767572659662179814404779398428983313676062913102454994330996213061915456022447725598179743161102145716579311476842401343323974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1152804951277832953545025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2518613973713893582799645012825004249112012662139800162767270202996495500174973502129475760244363964081263462508704290838289298036991754083552460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152138068194726021955584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961 : Int) * 1152804951277832953545025 * (2518613973713893582799645012825004249112012662139800162767270202996495500174973502129475760244363964081263462508704290838289298036991754083552460800000000000 : Int) = (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961 : Int) * 2520071803377119886625602767572659662179814404779398428983313676062913102454994330996213061915456022447725598179743161102145716579311476842401343323974609375 * (1152138068194726021955584 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))) = N3.frac (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961) (2518613973713893582799645012825004249112012662139800162767270202996495500174973502129475760244363964081263462508704290838289298036991754083552460800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2518613973713893582799645012825004249112012662139800162767270202996495500174973502129475760244363964081263462508704290838289298036991754083552460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1259306986856946791399822506412502124556006331069900081383635101498247750087486751064737880122181982040631731254352145419144649018495877041776230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961 : Int) * (1259306986856946791399822506412502124556006331069900081383635101498247750087486751064737880122181982040631731254352145419144649018495877041776230400000000000 : Int) = (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961 : Int) * 1 * 2518613973713893582799645012825004249112012662139800162767270202996495500174973502129475760244363964081263462508704290838289298036991754083552460800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2)))) = N3.frac (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961) (1259306986856946791399822506412502124556006331069900081383635101498247750087486751064737880122181982040631731254352145419144649018495877041776230400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G036082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G036082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G036082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047863468735 : Int) * 549755813888 - (523931734367 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G036082F01LogUp - q11EdgeS000G036082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047863468734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523931734367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1047863468734 : Int) = (1 : Int) * 1099511627776 * (523931734367 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082F01LogUp - q11EdgeS000G036082F01LogDown) / q11EdgeS000G036082F01LogDown) = N3.frac (1) (1047863468734) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1259306986856946791399822506412502124556006331069900081383635101498247750087486751064737880122181982040631731254352145419144649018495877041776230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2770475371085282941079609514107504674023213928353780179043997223296145050192470852342423336268800360489389808759574719922118227840690929491907706880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1156939002881333440096586899794770861774599358384354371719413322114082647417149517741821387523602974963803246567767637169346909008392 : Int) * 1259306986856946791399822506412502124556006331069900081383635101498247750087486751064737880122181982040631731254352145419144649018495877041776230400000000000 - (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961 : Int) * 24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125) * (2770475371085282941079609514107504674023213928353780179043997223296145050192470852342423336268800360489389808759574719922118227840690929491907706880000000000 : Int) = (-133295346779883207266299154701257542663187553370143269633561749368131872676943124423916984816280892252374500443196218108990544900897403981744462224787730607 : Int) * 24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 * 1259306986856946791399822506412502124556006331069900081383635101498247750087486751064737880122181982040631731254352145419144649018495877041776230400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))))) = N3.frac (-133295346779883207266299154701257542663187553370143269633561749368131872676943124423916984816280892252374500443196218108990544900897403981744462224787730607) (2770475371085282941079609514107504674023213928353780179043997223296145050192470852342423336268800360489389808759574719922118227840690929491907706880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2770475371085282941079609514107504674023213928353780179043997223296145050192470852342423336268800360489389808759574719922118227840690929491907706880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-133295346779883207266299154701257542663187553370143269633561749368131872676943124423916984816280892252374500443196218108990544900897403981744462224787730607 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2770475371085282941079609514107504674023213928353780179043997223296145050192470852342423336268800360489389808759574719922118227840690929491907706880000000000) * (135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 : Int) = (368559249137414315857302608020954379956382193736388906521229071427717375526891138316543744241303207628075233767435933319817374323685480715580064567451808061480183533 : Int) * 2770475371085282941079609514107504674023213928353780179043997223296145050192470852342423336268800360489389808759574719922118227840690929491907706880000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))))) + ((q11EdgeS000G036082F01LogK : Rat) * L2.lo)) = N3.frac (368559249137414315857302608020954379956382193736388906521229071427717375526891138316543744241303207628075233767435933319817374323685480715580064567451808061480183533) (135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1259306986856946791399822506412502124556006331069900081383635101498247750087486751064737880122181982040631731254352145419144649018495877041776230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1156939002881333440096586899794770861774599358384354371719413322114082647417149517741821387523602974963803246567767637169346909008392 : Int) * 1259306986856946791399822506412502124556006331069900081383635101498247750087486751064737880122181982040631731254352145419144649018495877041776230400000000000 + (2271553945241462397507965222038545362277350995732122598505496672964773938131022622860248287519458821357038728886417663368281626444092961 : Int) * 24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125) * (13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000 : Int) = (-666476733899416036281521586710975540570762531965868350197707024934552666217594695314359897442521963558947039890552996475097872468985831314620115342168607893 : Int) * 24046383394190888613209584233281345112932818947696360144958649213242723022615208572587453595379531911375129215124579172224373095703125 * 1259306986856946791399822506412502124556006331069900081383635101498247750087486751064737880122181982040631731254352145419144649018495877041776230400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))))) = N3.frac (-666476733899416036281521586710975540570762531965868350197707024934552666217594695314359897442521963558947039890552996475097872468985831314620115342168607893) (13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047863468734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-666476733899416036281521586710975540570762531965868350197707024934552666217594695314359897442521963558947039890552996475097872468985831314620115342168607893 : Int) * 1047863468734 + (1 : Int) * 13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000) * (13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000 : Int) = (-666476733886196397207585286810186553962672853626420557042450064760365758359263351251368718023452273281561733488358494028155892806846127760041273742168607893 : Int) * 13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000 * 1047863468734 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))))) + ((q11EdgeS000G036082F01LogUp - q11EdgeS000G036082F01LogDown) / q11EdgeS000G036082F01LogDown)) = N3.frac (-666476733886196397207585286810186553962672853626420557042450064760365758359263351251368718023452273281561733488358494028155892806846127760041273742168607893) (13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-666476733886196397207585286810186553962672853626420557042450064760365758359263351251368718023452273281561733488358494028155892806846127760041273742168607893 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000) * (135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 : Int) = (368559249137543413896163154838511087165121032637819042113082811277789340454687351356916196458703613927168585676156622809334802330256109490454316539508291105736415507 : Int) * 13852376855426414705398047570537523370116069641768900895219986116480725250962354261712116681344001802446949043797873599610591139203454647459538534400000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))))) + ((q11EdgeS000G036082F01LogUp - q11EdgeS000G036082F01LogDown) / q11EdgeS000G036082F01LogDown)) + ((q11EdgeS000G036082F01LogK : Rat) * L2.hi)) = N3.frac (368559249137543413896163154838511087165121032637819042113082811277789340454687351356916196458703613927168585676156622809334802330256109490454316539508291105736415507) (135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995592948420 : Int) * 135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 ≤ (368559249137414315857302608020954379956382193736388906521229071427717375526891138316543744241303207628075233767435933319817374323685480715580064567451808061480183533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82432631861412259679648084883925513823337965700593302420694235058326646614452296823475641400154410784853570328996894947322223659038012982267310112395680336060612608 rfl
  have hInt115 : (368559249137414315857302608020954379956382193736388906521229071427717375526891138316543744241303207628075233767435933319817374323685480715580064567451808061480183533 : Int) * 1099511627776 < ((2995592948420 : Int)+1) * 135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52844485867361321427754723422104987837951776894806120384188441860430435914476944013556748066095606817167416426841714423874955434745723809329745887604319663939387391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))))) + ((q11EdgeS000G036082F01LogK : Rat) * L2.lo))) = N3.frac (2995592948420) 1099511627776 := root129_rdn_cert (2995592948420 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995592948422 : Int)-1) * 135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 < (368559249137543413896163154838511087165121032637819042113082811277789340454687351356916196458703613927168585676156622809334802330256109490454316539508291105736415507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89100308982887814209476914844969184745728222044692547481675906643566072513915998849144613013799663320314453921520041801487912339067711696871992316309145301058322431 rfl
  have hInt119 : (368559249137543413896163154838511087165121032637819042113082811277789340454687351356916196458703613927168585676156622809334802330256109490454316539508291105736415507 : Int) * 1099511627776 ≤ (2995592948422 : Int) * 135277117728773581107402808306030501661289742595399422804882676918757082528929240837032389466250017602020986755838609371197179093783736791597056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46176808745885766897925893461061316915561520550706875323206770275191010015013241987887776452450354281706532834318567569709266754716025094725063683690854698941677568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))))) + ((q11EdgeS000G036082F01LogUp - q11EdgeS000G036082F01LogDown) / q11EdgeS000G036082F01LogDown)) + ((q11EdgeS000G036082F01LogK : Rat) * L2.hi))) = N3.frac (2995592948422) 1099511627776 := root129_rup_cert (2995592948422 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082F01LogPositive.lo = N3.frac (748898237105) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G036082F01LogPositive.hi = N3.frac (1497796474211) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995592948420 : Int) * 274877906944 = (748898237105 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))))) + ((q11EdgeS000G036082F01LogK : Rat) * L2.lo))) = q11EdgeS000G036082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995592948422 : Int) * 549755813888 = (1497796474211 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082F01LogY * q11EdgeS000G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F01LogY) * q11EdgeS000G036082F01LogP6) / ((1 : Rat) - (q11EdgeS000G036082F01LogY ^ 2))))) + ((q11EdgeS000G036082F01LogUp - q11EdgeS000G036082F01LogDown) / q11EdgeS000G036082F01LogDown)) + ((q11EdgeS000G036082F01LogK : Rat) * L2.hi))) = q11EdgeS000G036082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082F01LogValue : QI := ⟨((748898237105 : Rat) / 274877906944), ((1497796474211 : Rat) / 549755813888)⟩
theorem q11EdgeS000G036082F01LogValue_exact : logI q11EdgeS000G036082F01LogArgument = q11EdgeS000G036082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082F01LogArgument q11EdgeS000G036082F01LogK q11EdgeS000G036082F01LogPositive q11EdgeS000G036082F01LogValue q11EdgeS000G036082F01LogK_exact q11EdgeS000G036082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F01LogArgument = N3.frac (610893739074735264051456629163175238765401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (610893739074735264051456629163175238765401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610893739074735264051456629163175238765400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F01LogPositive.lo = N3.frac (748898237105) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G036082F01LogPositive.hi = N3.frac (1497796474211) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G036082F01LogValue.lo = N3.frac (748898237105) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G036082F01LogValue.hi = N3.frac (1497796474211) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748898237105 : Int) * 274877906944 = (748898237105 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G036082F01LogPositive.lo = q11EdgeS000G036082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1497796474211 : Int) * 549755813888 = (1497796474211 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G036082F01LogPositive.hi = q11EdgeS000G036082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082F01AtanMagnitude : Rat := ((781491685906918737701 : Rat) / 12825128970000000000)
def q11EdgeS000G036082F01AtanReduced : Rat := ((12825128970000000000 : Rat) / 781491685906918737701)
def q11EdgeS000G036082F01AtanRatio : Rat := ((12825128970000000000 : Rat) / 781491685906918737701)
def q11EdgeS000G036082F01AtanDown : Rat := ((18044182279 : Rat) / 1099511627776)
def q11EdgeS000G036082F01AtanUp : Rat := ((2255522785 : Rat) / 137438953472)
def q11EdgeS000G036082F01AtanIndex : Nat := 0
theorem q11EdgeS000G036082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082F01AtanArgument = q11EdgeS000G036082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082F01AtanArgument = N3.frac (781491685906918737701) (12825128970000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (0 : Int) * 12825128970000000000 ≤ (781491685906918737701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781491685906918737701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082F01AtanMagnitude = N3.frac (781491685906918737701) (12825128970000000000) := rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781491685906918737701 : Int) * 12825128970000000000 = (781491685906918737701 : Int) * 12825128970000000000 := rfl
  have hBridge11 : q11EdgeS000G036082F01AtanArgument = q11EdgeS000G036082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082F01AtanMagnitude = q11EdgeS000G036082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G036082F01AtanMagnitude = N3.frac (781491685906918737701) (12825128970000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (1 : Int) * 12825128970000000000 < (781491685906918737701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768666556936918737700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12825128970000000000 * (781491685906918737701 : Int) = (12825128970000000000 : Int) * 1 * (781491685906918737701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082F01AtanMagnitude) = N3.frac (12825128970000000000) (781491685906918737701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082F01AtanReduced = N3.frac (12825128970000000000) (781491685906918737701) := rfl
  have hInt14 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12825128970000000000 : Int) * 781491685906918737701 = (12825128970000000000 : Int) * 781491685906918737701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082F01AtanMagnitude) = q11EdgeS000G036082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082F01AtanIndex_exact : atIdx q11EdgeS000G036082F01AtanReduced = q11EdgeS000G036082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G036082F01AtanReduced = N3.frac (12825128970000000000) (781491685906918737701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (781491685906918737701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781491685906918737700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12825128970000000000 : Int) * 8 < (1 : Int) * 781491685906918737701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678890654146918737700 rfl
  have hBridge13 : q11EdgeS000G036082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082F01AtanIndex]
theorem q11EdgeS000G036082F01AtanRatio_exact : (q11EdgeS000G036082F01AtanReduced - (q11EdgeS000G036082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082F01AtanReduced * ((q11EdgeS000G036082F01AtanIndex : Rat) / 4)) = q11EdgeS000G036082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G036082F01AtanReduced = N3.frac (12825128970000000000) (781491685906918737701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12825128970000000000 : Int) * 1 - (0 : Int) * 781491685906918737701) * (781491685906918737701 : Int) = (12825128970000000000 : Int) * 781491685906918737701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082F01AtanReduced - ((q11EdgeS000G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12825128970000000000) (781491685906918737701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12825128970000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 781491685906918737701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082F01AtanReduced * ((q11EdgeS000G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082F01AtanReduced * ((q11EdgeS000G036082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12825128970000000000 : Int) * 1 * (781491685906918737701 : Int) = (12825128970000000000 : Int) * 781491685906918737701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F01AtanReduced - ((q11EdgeS000G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F01AtanReduced * ((q11EdgeS000G036082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12825128970000000000) (781491685906918737701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082F01AtanRatio = N3.frac (12825128970000000000) (781491685906918737701) := rfl
  have hInt35 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (781491685906918737701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12825128970000000000 : Int) * 781491685906918737701 = (12825128970000000000 : Int) * 781491685906918737701 := rfl
  have hBridge38 : ((q11EdgeS000G036082F01AtanReduced - ((q11EdgeS000G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F01AtanReduced * ((q11EdgeS000G036082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082F01AtanDown_exact : rdn q11EdgeS000G036082F01AtanRatio = q11EdgeS000G036082F01AtanDown := by
  have hBridge1 : q11EdgeS000G036082F01AtanRatio = N3.frac (12825128970000000000) (781491685906918737701) := rfl
  have hInt2 : 0 < (781491685906918737701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18044182279 : Int) * 781491685906918737701 ≤ (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214377140402566599421 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 < ((18044182279 : Int)+1) * 781491685906918737701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567114545504352138279 rfl
  have hBridge5 : (rdn q11EdgeS000G036082F01AtanRatio) = N3.frac (18044182279) 1099511627776 := root129_rdn_cert (18044182279 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18044182279 : Int) * 1099511627776 = (18044182279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082F01AtanRatio) = q11EdgeS000G036082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082F01AtanUp_exact : rup q11EdgeS000G036082F01AtanRatio = q11EdgeS000G036082F01AtanUp := by
  have hBridge1 : q11EdgeS000G036082F01AtanRatio = N3.frac (12825128970000000000) (781491685906918737701) := rfl
  have hInt2 : 0 < (781491685906918737701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18044182280 : Int)-1) * 781491685906918737701 < (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214377140402566599420 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 ≤ (18044182280 : Int) * 781491685906918737701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 567114545504352138280 rfl
  have hBridge5 : (rup q11EdgeS000G036082F01AtanRatio) = N3.frac (18044182280) 1099511627776 := root129_rup_cert (18044182280 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F01AtanUp = N3.frac (2255522785) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18044182280 : Int) * 137438953472 = (2255522785 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082F01AtanRatio) = q11EdgeS000G036082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082F01AtanH0 : Rat := ((8946692699443596568640411776358420713745975753039566092454071760061510317078257690335027668912794754118096882146884754168693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G036082F01AtanH1 : Rat := ((2466666439545893185441712158361170797739039334440008220705402099123269298924470536450715623412479867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G036082F01AtanH2 : Rat := ((1224189517495410167183227629715343667131182274168852698592662071009940550293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G036082F01AtanH3 : Rat := ((144658360250251712525288725077647880251363355536095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G036082F01AtanH4 : Rat := ((13295253683133860923063367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G036082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F01AtanP1 : Rat := ((325592514117777633841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G036082F01AtanP2 : Rat := ((106010485249535227804396903581184668413281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G036082F01AtanP3 : Rat := ((34516220415241756267422779666590300166755501271816408079442321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G036082F01AtanP4 : Rat := ((11238222982841926110527031677671504659622635316423312322799939736141385722217184961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G036082F01AtanP5 : Rat := ((3659081275199692898425405307919532900754650535260011826920791950249884934880525187252622903014429865201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G036082F01AtanP6 : Rat := ((1191369471753551797451203140020860218670583768443586717716641862633229464984747721670642868672463779125558681117018365867041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G036082F01AtanH6_exact : hsum (-q11EdgeS000G036082F01AtanDown ^ 2) 6 0 = q11EdgeS000G036082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge8 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (-325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082F01AtanH5_exact : hsum (-q11EdgeS000G036082F01AtanDown ^ 2) 5 1 = q11EdgeS000G036082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge8 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (-325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-325592514117777633841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH6)) = q11EdgeS000G036082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F01AtanDown ^ 2) 5 0 q11EdgeS000G036082F01AtanH6 q11EdgeS000G036082F01AtanH5 q11EdgeS000G036082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8be22123ecc1eea : q11EdgeS000G036082F01AtanH4 = N3.frac (13295253683133860923063367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanH4_exact : hsum (-q11EdgeS000G036082F01AtanDown ^ 2) 4 2 = q11EdgeS000G036082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge8 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (-325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F01AtanH4 = N3.frac (13295253683133860923063367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8be22123ecc1eea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-325592514117777633841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-325592514117777633841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH5) = N3.frac (-325592514117777633841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-325592514117777633841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295253683133860923063367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH5)) = N3.frac (13295253683133860923063367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295253683133860923063367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295253683133860923063367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH5)) = q11EdgeS000G036082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F01AtanDown ^ 2) 4 1 q11EdgeS000G036082F01AtanH5 q11EdgeS000G036082F01AtanH4 q11EdgeS000G036082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dfd13a90cb1d4c81 : q11EdgeS000G036082F01AtanH3 = N3.frac (144658360250251712525288725077647880251363355536095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanH3_exact : hsum (-q11EdgeS000G036082F01AtanDown ^ 2) 3 3 = q11EdgeS000G036082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge8 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (-325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F01AtanH3 = N3.frac (144658360250251712525288725077647880251363355536095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfd13a90cb1d4c81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F01AtanH4 = N3.frac (13295253683133860923063367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8be22123ecc1eea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-325592514117777633841 : Int) * (13295253683133860923063367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4328835072525196696581908752019813510566602647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH4) = N3.frac (-4328835072525196696581908752019813510566602647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4328835072525196696581908752019813510566602647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144658360250251712525288725077647880251363355536095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH4)) = N3.frac (144658360250251712525288725077647880251363355536095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144658360250251712525288725077647880251363355536095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144658360250251712525288725077647880251363355536095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH4)) = q11EdgeS000G036082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F01AtanDown ^ 2) 3 2 q11EdgeS000G036082F01AtanH4 q11EdgeS000G036082F01AtanH3 q11EdgeS000G036082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69d8c0ae3be97f9d : q11EdgeS000G036082F01AtanH2 = N3.frac (1224189517495410167183227629715343667131182274168852698592662071009940550293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanH2_exact : hsum (-q11EdgeS000G036082F01AtanDown ^ 2) 2 4 = q11EdgeS000G036082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge8 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (-325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F01AtanH2 = N3.frac (1224189517495410167183227629715343667131182274168852698592662071009940550293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69d8c0ae3be97f9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F01AtanH3 = N3.frac (144658360250251712525288725077647880251363355536095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfd13a90cb1d4c81
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-325592514117777633841 : Int) * (144658360250251712525288725077647880251363355536095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-47099679202034643599507659899772867452813273190247877122205297168990895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH3) = N3.frac (-47099679202034643599507659899772867452813273190247877122205297168990895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-47099679202034643599507659899772867452813273190247877122205297168990895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224189517495410167183227629715343667131182274168852698592662071009940550293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH3)) = N3.frac (1224189517495410167183227629715343667131182274168852698592662071009940550293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224189517495410167183227629715343667131182274168852698592662071009940550293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224189517495410167183227629715343667131182274168852698592662071009940550293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH3)) = q11EdgeS000G036082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F01AtanDown ^ 2) 2 3 q11EdgeS000G036082F01AtanH3 q11EdgeS000G036082F01AtanH2 q11EdgeS000G036082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5113a71846089d9 : q11EdgeS000G036082F01AtanH1 = N3.frac (2466666439545893185441712158361170797739039334440008220705402099123269298924470536450715623412479867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanH1_exact : hsum (-q11EdgeS000G036082F01AtanDown ^ 2) 1 5 = q11EdgeS000G036082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge8 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (-325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F01AtanH1 = N3.frac (2466666439545893185441712158361170797739039334440008220705402099123269298924470536450715623412479867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5113a71846089d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F01AtanH2 = N3.frac (1224189517495410167183227629715343667131182274168852698592662071009940550293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69d8c0ae3be97f9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-325592514117777633841 : Int) * (1224189517495410167183227629715343667131182274168852698592662071009940550293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-398586942757959724537912264661894627084388881925728583430957911394484352169298825805586999265413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH2) = N3.frac (-398586942757959724537912264661894627084388881925728583430957911394484352169298825805586999265413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-398586942757959724537912264661894627084388881925728583430957911394484352169298825805586999265413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466666439545893185441712158361170797739039334440008220705402099123269298924470536450715623412479867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH2)) = N3.frac (2466666439545893185441712158361170797739039334440008220705402099123269298924470536450715623412479867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466666439545893185441712158361170797739039334440008220705402099123269298924470536450715623412479867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466666439545893185441712158361170797739039334440008220705402099123269298924470536450715623412479867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH2)) = q11EdgeS000G036082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F01AtanDown ^ 2) 1 4 q11EdgeS000G036082F01AtanH2 q11EdgeS000G036082F01AtanH1 q11EdgeS000G036082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c387657b7e9d5968 : q11EdgeS000G036082F01AtanH0 = N3.frac (8946692699443596568640411776358420713745975753039566092454071760061510317078257690335027668912794754118096882146884754168693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanH0_exact : hsum (-q11EdgeS000G036082F01AtanDown ^ 2) 0 6 = q11EdgeS000G036082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge8 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (-325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F01AtanH0 = N3.frac (8946692699443596568640411776358420713745975753039566092454071760061510317078257690335027668912794754118096882146884754168693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c387657b7e9d5968
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F01AtanH1 = N3.frac (2466666439545893185441712158361170797739039334440008220705402099123269298924470536450715623412479867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5113a71846089d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-325592514117777633841 : Int) * (2466666439545893185441712158361170797739039334440008220705402099123269298924470536450715623412479867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-803128127541694517348154632015430806454819113693379504162910351833693210097049056693480202882831807307608738685310379147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH1) = N3.frac (-803128127541694517348154632015430806454819113693379504162910351833693210097049056693480202882831807307608738685310379147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-803128127541694517348154632015430806454819113693379504162910351833693210097049056693480202882831807307608738685310379147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946692699443596568640411776358420713745975753039566092454071760061510317078257690335027668912794754118096882146884754168693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH1)) = N3.frac (8946692699443596568640411776358420713745975753039566092454071760061510317078257690335027668912794754118096882146884754168693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946692699443596568640411776358420713745975753039566092454071760061510317078257690335027668912794754118096882146884754168693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946692699443596568640411776358420713745975753039566092454071760061510317078257690335027668912794754118096882146884754168693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F01AtanDown ^ 2)) * q11EdgeS000G036082F01AtanH1)) = q11EdgeS000G036082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F01AtanDown ^ 2) 0 5 q11EdgeS000G036082F01AtanH1 q11EdgeS000G036082F01AtanH0 q11EdgeS000G036082F01AtanH1_exact hBridge33
theorem q11EdgeS000G036082F01AtanP0_exact : (q11EdgeS000G036082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dc18549dde41a0ce : q11EdgeS000G036082F01AtanP1 = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanP1_exact : (q11EdgeS000G036082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G036082F01AtanP1 = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc18549dde41a0ce
  have hBridge2 : q11EdgeS000G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge10 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (325592514117777633841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F01AtanP0 * (q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325592514117777633841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (325592514117777633841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F01AtanP0 * (q11EdgeS000G036082F01AtanDown ^ 2)) = q11EdgeS000G036082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01AtanDown ^ 2) 0 q11EdgeS000G036082F01AtanP0 q11EdgeS000G036082F01AtanP1 q11EdgeS000G036082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d6feef7f286dcfdb : q11EdgeS000G036082F01AtanP2 = N3.frac (106010485249535227804396903581184668413281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanP2_exact : (q11EdgeS000G036082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G036082F01AtanP2 = N3.frac (106010485249535227804396903581184668413281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6feef7f286dcfdb
  have hBridge2 : q11EdgeS000G036082F01AtanP1 = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc18549dde41a0ce
  have hBridge3 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge10 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325592514117777633841 : Int) * (325592514117777633841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (106010485249535227804396903581184668413281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F01AtanP1 * (q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (106010485249535227804396903581184668413281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106010485249535227804396903581184668413281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (106010485249535227804396903581184668413281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F01AtanP1 * (q11EdgeS000G036082F01AtanDown ^ 2)) = q11EdgeS000G036082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01AtanDown ^ 2) 1 q11EdgeS000G036082F01AtanP1 q11EdgeS000G036082F01AtanP2 q11EdgeS000G036082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8de3d5c597c6c35 : q11EdgeS000G036082F01AtanP3 = N3.frac (34516220415241756267422779666590300166755501271816408079442321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanP3_exact : (q11EdgeS000G036082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G036082F01AtanP3 = N3.frac (34516220415241756267422779666590300166755501271816408079442321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8de3d5c597c6c35
  have hBridge2 : q11EdgeS000G036082F01AtanP2 = N3.frac (106010485249535227804396903581184668413281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6feef7f286dcfdb
  have hBridge3 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge10 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106010485249535227804396903581184668413281 : Int) * (325592514117777633841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34516220415241756267422779666590300166755501271816408079442321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F01AtanP2 * (q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (34516220415241756267422779666590300166755501271816408079442321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34516220415241756267422779666590300166755501271816408079442321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34516220415241756267422779666590300166755501271816408079442321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F01AtanP2 * (q11EdgeS000G036082F01AtanDown ^ 2)) = q11EdgeS000G036082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01AtanDown ^ 2) 2 q11EdgeS000G036082F01AtanP2 q11EdgeS000G036082F01AtanP3 q11EdgeS000G036082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4c3c674a10c9984 : q11EdgeS000G036082F01AtanP4 = N3.frac (11238222982841926110527031677671504659622635316423312322799939736141385722217184961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanP4_exact : (q11EdgeS000G036082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G036082F01AtanP4 = N3.frac (11238222982841926110527031677671504659622635316423312322799939736141385722217184961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4c3c674a10c9984
  have hBridge2 : q11EdgeS000G036082F01AtanP3 = N3.frac (34516220415241756267422779666590300166755501271816408079442321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8de3d5c597c6c35
  have hBridge3 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge10 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34516220415241756267422779666590300166755501271816408079442321 : Int) * (325592514117777633841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11238222982841926110527031677671504659622635316423312322799939736141385722217184961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F01AtanP3 * (q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (11238222982841926110527031677671504659622635316423312322799939736141385722217184961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11238222982841926110527031677671504659622635316423312322799939736141385722217184961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11238222982841926110527031677671504659622635316423312322799939736141385722217184961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F01AtanP3 * (q11EdgeS000G036082F01AtanDown ^ 2)) = q11EdgeS000G036082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01AtanDown ^ 2) 3 q11EdgeS000G036082F01AtanP3 q11EdgeS000G036082F01AtanP4 q11EdgeS000G036082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6cabee9c8bb53ed7 : q11EdgeS000G036082F01AtanP5 = N3.frac (3659081275199692898425405307919532900754650535260011826920791950249884934880525187252622903014429865201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanP5_exact : (q11EdgeS000G036082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G036082F01AtanP5 = N3.frac (3659081275199692898425405307919532900754650535260011826920791950249884934880525187252622903014429865201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cabee9c8bb53ed7
  have hBridge2 : q11EdgeS000G036082F01AtanP4 = N3.frac (11238222982841926110527031677671504659622635316423312322799939736141385722217184961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4c3c674a10c9984
  have hBridge3 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge10 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11238222982841926110527031677671504659622635316423312322799939736141385722217184961 : Int) * (325592514117777633841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3659081275199692898425405307919532900754650535260011826920791950249884934880525187252622903014429865201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F01AtanP4 * (q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (3659081275199692898425405307919532900754650535260011826920791950249884934880525187252622903014429865201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3659081275199692898425405307919532900754650535260011826920791950249884934880525187252622903014429865201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3659081275199692898425405307919532900754650535260011826920791950249884934880525187252622903014429865201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F01AtanP4 * (q11EdgeS000G036082F01AtanDown ^ 2)) = q11EdgeS000G036082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01AtanDown ^ 2) 4 q11EdgeS000G036082F01AtanP4 q11EdgeS000G036082F01AtanP5 q11EdgeS000G036082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_506cca7ef0ed2504 : q11EdgeS000G036082F01AtanP6 = N3.frac (1191369471753551797451203140020860218670583768443586717716641862633229464984747721670642868672463779125558681117018365867041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanP6_exact : (q11EdgeS000G036082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G036082F01AtanP6 = N3.frac (1191369471753551797451203140020860218670583768443586717716641862633229464984747721670642868672463779125558681117018365867041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_506cca7ef0ed2504
  have hBridge2 : q11EdgeS000G036082F01AtanP5 = N3.frac (3659081275199692898425405307919532900754650535260011826920791950249884934880525187252622903014429865201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cabee9c8bb53ed7
  have hBridge3 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18044182279 : Int) * (18044182279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (325592514117777633841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F01AtanDown ^ 2) = (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanDown) := pow_two q11EdgeS000G036082F01AtanDown
  have hBridge10 : (q11EdgeS000G036082F01AtanDown ^ 2) = N3.frac (325592514117777633841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3659081275199692898425405307919532900754650535260011826920791950249884934880525187252622903014429865201 : Int) * (325592514117777633841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1191369471753551797451203140020860218670583768443586717716641862633229464984747721670642868672463779125558681117018365867041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F01AtanP5 * (q11EdgeS000G036082F01AtanDown ^ 2)) = N3.frac (1191369471753551797451203140020860218670583768443586717716641862633229464984747721670642868672463779125558681117018365867041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1191369471753551797451203140020860218670583768443586717716641862633229464984747721670642868672463779125558681117018365867041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1191369471753551797451203140020860218670583768443586717716641862633229464984747721670642868672463779125558681117018365867041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F01AtanP5 * (q11EdgeS000G036082F01AtanDown ^ 2)) = q11EdgeS000G036082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F01AtanDown ^ 2) 5 q11EdgeS000G036082F01AtanP5 q11EdgeS000G036082F01AtanP6 q11EdgeS000G036082F01AtanP5_exact hBridge19
def q11EdgeS000G036082F01AtanSeries : QI := ⟨((2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Rat) / (45045 * 2 ^ 520)), ((2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G036082F01AtanShifted : QI := ⟨((2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Rat) / (45045 * 2 ^ 520)), ((2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G036082F01AtanPositive : QI := ⟨((4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G036082F01AtanValue : QI := ⟨((854533131773 : Rat) / 549755813888), ((427266565887 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_22a958df92ea9ff3 : q11EdgeS000G036082F01AtanSeries.lo = N3.frac (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b3909620da15bfa : q11EdgeS000G036082F01AtanSeries.hi = N3.frac (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanSeries_exact : atser q11EdgeS000G036082F01AtanRatio = q11EdgeS000G036082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082F01AtanRatio q11EdgeS000G036082F01AtanDown q11EdgeS000G036082F01AtanUp q11EdgeS000G036082F01AtanH0 q11EdgeS000G036082F01AtanP6 q11EdgeS000G036082F01AtanSeries
    q11EdgeS000G036082F01AtanDown_exact q11EdgeS000G036082F01AtanUp_exact q11EdgeS000G036082F01AtanH0_exact q11EdgeS000G036082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F01AtanDown = N3.frac (18044182279) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082F01AtanUp = N3.frac (2255522785) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G036082F01AtanH0 = N3.frac (8946692699443596568640411776358420713745975753039566092454071760061510317078257690335027668912794754118096882146884754168693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c387657b7e9d5968
  have hBridge7 : q11EdgeS000G036082F01AtanP6 = N3.frac (1191369471753551797451203140020860218670583768443586717716641862633229464984747721670642868672463779125558681117018365867041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_506cca7ef0ed2504
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18044182279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18044182279 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18044182279 : Int) * (8946692699443596568640411776358420713745975753039566092454071760061510317078257690335027668912794754118096882146884754168693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (161435753862958818363886525298229526195401667390560218871309037274296244413399168472138775836370930298621926034039969356226001607191347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanH0) = N3.frac (161435753862958818363886525298229526195401667390560218871309037274296244413399168472138775836370930298621926034039969356226001607191347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18044182279 : Int) * (1191369471753551797451203140020860218670583768443586717716641862633229464984747721670642868672463779125558681117018365867041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21497287909957030398877597066393561648071812573134806863022404441116071388618435844655038325437395178566776069786314722695599682366439 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanP6) = N3.frac (21497287909957030398877597066393561648071812573134806863022404441116071388618435844655038325437395178566776069786314722695599682366439) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21497287909957030398877597066393561648071812573134806863022404441116071388618435844655038325437395178566776069786314722695599682366439 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21497287909957030398877597066393561648071812573134806863022404441116071388618435844655038325437395178566776069786314722695599682366439 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanP6) / (13 : Rat)) = N3.frac (21497287909957030398877597066393561648071812573134806863022404441116071388618435844655038325437395178566776069786314722695599682366439) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((161435753862958818363886525298229526195401667390560218871309037274296244413399168472138775836370930298621926034039969356226001607191347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21497287909957030398877597066393561648071812573134806863022404441116071388618435844655038325437395178566776069786314722695599682366439 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanH0) - ((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanP6) / (13 : Rat))) = N3.frac (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((161435753862958818363886525298229526195401667390560218871309037274296244413399168472138775836370930298621926034039969356226001607191347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21497287909957030398877597066393561648071812573134806863022404441116071388618435844655038325437395178566776069786314722695599682366439 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2537130063700479356443089991562775909664504030146734027894333001899923213148905065716879906450232239576487924991589529944488569862397521410748907960624750279071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanH0) + ((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanP6) / (13 : Rat))) = N3.frac (2537130063700479356443089991562775909664504030146734027894333001899923213148905065716879906450232239576487924991589529944488569862397521410748907960624750279071) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2255522785 : Int) * 1099511627776 - (18044182279 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G036082F01AtanUp - q11EdgeS000G036082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2537130063700479356443089991562775909664504030146734027894333001899923213148905065716879906450232239576487924991589529944488569862397521410748907960624750279071 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanH0) + ((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F01AtanUp - q11EdgeS000G036082F01AtanDown)) = N3.frac (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082F01AtanSeries.lo = N3.frac (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22a958df92ea9ff3
  have hBridge52 : q11EdgeS000G036082F01AtanSeries.hi = N3.frac (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b3909620da15bfa
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanH0) - ((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanP6) / (13 : Rat))) = q11EdgeS000G036082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanH0) + ((q11EdgeS000G036082F01AtanDown * q11EdgeS000G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F01AtanUp - q11EdgeS000G036082F01AtanDown)) = q11EdgeS000G036082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_65d81e144b563e17 : q11EdgeS000G036082F01AtanShifted.lo = N3.frac (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4577e8e58c0180f : q11EdgeS000G036082F01AtanShifted.hi = N3.frac (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanShifted_exact : atanS q11EdgeS000G036082F01AtanReduced = q11EdgeS000G036082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082F01AtanReduced q11EdgeS000G036082F01AtanRatio q11EdgeS000G036082F01AtanIndex q11EdgeS000G036082F01AtanSeries q11EdgeS000G036082F01AtanShifted
    q11EdgeS000G036082F01AtanIndex_exact q11EdgeS000G036082F01AtanRatio_exact q11EdgeS000G036082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F01AtanSeries.lo = N3.frac (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22a958df92ea9ff3
  have hBridge5 : q11EdgeS000G036082F01AtanSeries.hi = N3.frac (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b3909620da15bfa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082F01AtanSeries.lo) = N3.frac (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082F01AtanSeries.hi) = N3.frac (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082F01AtanShifted.lo = N3.frac (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65d81e144b563e17
  have hBridge17 : q11EdgeS000G036082F01AtanShifted.hi = N3.frac (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4577e8e58c0180f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082F01AtanSeries.lo) = q11EdgeS000G036082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082F01AtanSeries.hi) = q11EdgeS000G036082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_529e9dab9c535331 : q11EdgeS000G036082F01AtanPositive.lo = N3.frac (4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc47c669073f76b4 : q11EdgeS000G036082F01AtanPositive.hi = N3.frac (4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F01AtanPositive_exact : atanP q11EdgeS000G036082F01AtanMagnitude = q11EdgeS000G036082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082F01AtanMagnitude q11EdgeS000G036082F01AtanReduced q11EdgeS000G036082F01AtanShifted q11EdgeS000G036082F01AtanPositive
    q11EdgeS000G036082F01AtanReduced_exact q11EdgeS000G036082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F01AtanMagnitude = N3.frac (781491685906918737701) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (1 : Int) * 12825128970000000000 < (781491685906918737701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768666556936918737700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082F01AtanShifted.lo = N3.frac (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65d81e144b563e17
  have hBridge24 : q11EdgeS000G036082F01AtanShifted.hi = N3.frac (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4577e8e58c0180f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2537130063841098519892073861625359956880537206389179631230676627390373938395229935692016248808551427988982920832483934056852331190722975475222448772246591256991 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F01AtanShifted.hi) = N3.frac (4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2537130063700479356442941015357559907443839808399063920512111864238791388937344320454102972075509113816084465575994248795901102104233902249720627454825950856801 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F01AtanShifted.lo) = N3.frac (4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082F01AtanPositive.lo = N3.frac (4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_529e9dab9c535331
  have hBridge46 : q11EdgeS000G036082F01AtanPositive.hi = N3.frac (4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc47c669073f76b4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F01AtanShifted.hi) = q11EdgeS000G036082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F01AtanShifted.lo) = q11EdgeS000G036082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082F01AtanValue_exact : atanI q11EdgeS000G036082F01AtanArgument = q11EdgeS000G036082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082F01AtanArgument q11EdgeS000G036082F01AtanMagnitude q11EdgeS000G036082F01AtanPositive q11EdgeS000G036082F01AtanValue
    q11EdgeS000G036082F01AtanMagnitude_exact q11EdgeS000G036082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F01AtanArgument = N3.frac (781491685906918737701) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (0 : Int) * 12825128970000000000 ≤ (781491685906918737701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781491685906918737701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F01AtanPositive.lo = N3.frac (4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_529e9dab9c535331
  have hBridge10 : q11EdgeS000G036082F01AtanPositive.hi = N3.frac (4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc47c669073f76b4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709066263546 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1294458059656945301890145078756323380171418001514075671557405208121111141041033432101393698982334165628827757401903067974369327431076792619966315430987577280112748749737951232 rfl
  have hInt13 : (4583882680106751284952951081422815715157543796856415912483343425413900148625727601340583794657612216315001553995948107322428756086508129906859779344372460278415630949603030557 : Int) * 1099511627776 < ((1709066263546 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1654539538996688908804737519115660696060554817766121397288091985396695796139937874392944327194072889548406056328615799997834498991111357981777355074281261119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G036082F01AtanPositive.lo) = N3.frac (1709066263546) 1099511627776 := root129_rdn_cert (1709066263546 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709066263548 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1294458075872355309373219058743084086134320838505314439953371261252224322998283072587360914810845539276153600740583113373008727604957905370515211850422412985878453218101428223 rfl
  have hInt17 : (4583882680109433382659215479478259637886370256773993066726780602039895222513997400220883272396439175092287133730568730650319762746074288418044609460473510291987055295781718499 : Int) * 1099511627776 ≤ (1709066263548 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1654539522781278901321663539128899990097651980774882628892125932265582614182688233906977111365561515901080212989935754599195098817230245231228458654846425414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G036082F01AtanPositive.hi) = N3.frac (1709066263548) 1099511627776 := root129_rup_cert (1709066263548 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082F01AtanValue.lo = N3.frac (854533131773) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G036082F01AtanValue.hi = N3.frac (427266565887) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709066263546 : Int) * 549755813888 = (854533131773 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082F01AtanPositive.lo) = q11EdgeS000G036082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709066263548 : Int) * 274877906944 = (427266565887 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082F01AtanPositive.hi) = q11EdgeS000G036082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082F01 : EV := ⟨⟨((104035700199 : Rat) / 68719476736), ((1664571203189 : Rat) / 1099511627776)⟩, ⟨((748898237105 : Rat) / 549755813888), ((1497796474211 : Rat) / 1099511627776)⟩, ⟨((854533131773 : Rat) / 549755813888), ((427266565887 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G036082F01AtU_exact : edge q11EdgeS000G036082F01U q11EdgeS000G036082Y = q11EdgeS000G036082F01 := by
  refine q11Edge082_exact q11EdgeS000G036082F01U q11EdgeS000G036082Y q11EdgeS000G036082F01LogArgument q11EdgeS000G036082F01AtanArgument q11EdgeS000G036082F01LogValue q11EdgeS000G036082F01AtanValue q11EdgeS000G036082F01
    q11EdgeS000G036082F01LogArgument_exact q11EdgeS000G036082F01AtanArgument_exact q11EdgeS000G036082F01LogValue_exact q11EdgeS000G036082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F01U = N3.frac (781491685906918737701) (200156827609215245000) := rfl
  have hBridge5 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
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
  have hInt17 : 0 < (200156827609215245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200156827609215244999 rfl
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (781491685906918737701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781491685906918737701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082F01LogValue.lo = N3.frac (748898237105) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G036082F01LogValue.hi = N3.frac (1497796474211) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748898237105 : Int) * (549755813888 : Int) = (748898237105 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.lo) = N3.frac (748898237105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1497796474211 : Int) * (1099511627776 : Int) = (1497796474211 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.hi) = N3.frac (1497796474211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082F01AtanValue.lo = N3.frac (854533131773) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G036082F01AtanValue.hi = N3.frac (427266565887) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748898237105 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199142423217 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.lo) - (1 : Rat)) = N3.frac (199142423217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (781491685906918737701 : Int) * (199142423217 : Int) * (110037379667544236223952322560000 : Int) = (155628148055442445731679955604117 : Int) * 200156827609215245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.lo) - (1 : Rat))) = N3.frac (155628148055442445731679955604117) (110037379667544236223952322560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (854533131773 : Int) * (171933405730537869099925504 : Int) = (17124215037698015255953125 : Int) * 40031365521843049 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082F01AtanValue.lo) = N3.frac (17124215037698015255953125) (171933405730537869099925504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((155628148055442445731679955604117 : Int) * 171933405730537869099925504 + (17124215037698015255953125 : Int) * 110037379667544236223952322560000) * (110037379667544236223952322560000 : Int) = (166587645679569175495489955604117 : Int) * 110037379667544236223952322560000 * 171933405730537869099925504 := rfl
  have hBridge57 : ((q11EdgeS000G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F01AtanValue.lo)) = N3.frac (166587645679569175495489955604117) (110037379667544236223952322560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1497796474211 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398284846435 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.hi) - (1 : Rat)) = N3.frac (398284846435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44014951867017694489580929024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (781491685906918737701 : Int) * (398284846435 : Int) * (44014951867017694489580929024000 : Int) = (62251259222333276629853365989187 : Int) * 200156827609215245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.hi) - (1 : Rat))) = N3.frac (62251259222333276629853365989187) (44014951867017694489580929024000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85966702865268934549962752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (427266565887 : Int) * (85966702865268934549962752 : Int) = (8562107518859027259984375 : Int) * 40031365521843049 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082F01AtanValue.hi) = N3.frac (8562107518859027259984375) (85966702865268934549962752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44014951867017694489580929024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85966702865268934549962752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44014951867017694489580929024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((62251259222333276629853365989187 : Int) * 85966702865268934549962752 + (8562107518859027259984375 : Int) * 44014951867017694489580929024000) * (44014951867017694489580929024000 : Int) = (66635058271989098586965365989187 : Int) * 44014951867017694489580929024000 * 85966702865268934549962752 := rfl
  have hBridge77 : ((q11EdgeS000G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F01AtanValue.hi)) = N3.frac (66635058271989098586965365989187) (44014951867017694489580929024000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110037379667544236223952322560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1664571203184 : Int) * 110037379667544236223952322560000 ≤ (166587645679569175495489955604117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95910649591737989390189086113792 rfl
  have hInt80 : (166587645679569175495489955604117 : Int) * 1099511627776 < ((1664571203184 : Int)+1) * 110037379667544236223952322560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14126730075806246833763236446207 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F01AtanValue.lo))) = N3.frac (1664571203184) 1099511627776 := root129_rdn_cert (1664571203184 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44014951867017694489580929024000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1664571203189 : Int)-1) * 44014951867017694489580929024000 < (66635058271989098586965365989187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39796842873706499528076256346111 rfl
  have hInt84 : (66635058271989098586965365989187 : Int) * 1099511627776 ≤ (1664571203189 : Int) * 44014951867017694489580929024000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4218108993311194961504672677888 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F01AtanValue.hi))) = N3.frac (1664571203189) 1099511627776 := root129_rup_cert (1664571203189 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082F01.g.lo = N3.frac (104035700199) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1664571203184 : Int) * 68719476736 = (104035700199 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F01AtanValue.lo))) = q11EdgeS000G036082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082F01.g.hi = N3.frac (1664571203189) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1664571203189 : Int) * 1099511627776 = (1664571203189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F01AtanValue.hi))) = q11EdgeS000G036082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082F01.l.lo = N3.frac (748898237105) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748898237105 : Int) * 549755813888 = (748898237105 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.lo) = q11EdgeS000G036082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082F01.l.hi = N3.frac (1497796474211) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1497796474211 : Int) * 1099511627776 = (1497796474211 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F01LogValue.hi) = q11EdgeS000G036082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082F01.a.lo = N3.frac (854533131773) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854533131773 : Int) * 549755813888 = (854533131773 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G036082F01AtanValue.lo = q11EdgeS000G036082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082F01.a.hi = N3.frac (427266565887) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427266565887 : Int) * 274877906944 = (427266565887 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G036082F01AtanValue.hi = q11EdgeS000G036082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082F01_exact : edge (q11EdgeS000G036082X + frequencyEdge 1) q11EdgeS000G036082Y = q11EdgeS000G036082F01 := by
  rw [q11EdgeS000G036082F01U_exact]
  exact q11EdgeS000G036082F01AtU_exact

end Li2Lean.P0.Q11Data
end
