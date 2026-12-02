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
def q11EdgeS000G036082P04U : Rat := ((331138823786184436451 : Rat) / 200156827609215245000)
def q11EdgeS000G036082P04LogArgument : Rat := ((109817404551594840773590842463776457475401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082P04AtanArgument : Rat := ((331138823786184436451 : Rat) / 12825128970000000000)
theorem q11EdgeS000G036082P04U_exact : q11EdgeS000G036082X - pinnedEdge 4 = q11EdgeS000G036082P04U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 32 - (24 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (331138823786184436451 : Int) * 200156827609215245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G036082X - pinnedEdge 4) = N3.frac (331138823786184436451) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082P04U = N3.frac (331138823786184436451) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (331138823786184436451 : Int) * 200156827609215245000 = (331138823786184436451 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X - pinnedEdge 4) = q11EdgeS000G036082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082P04LogArgument_exact : q11EdgeS000G036082P04U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082P04LogArgument := by
  have hBridge1 : q11EdgeS000G036082P04U = N3.frac (331138823786184436451) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (331138823786184436451 : Int) * (331138823786184436451 : Int) * (40062755638585110169598444740410025000000 : Int) = (109652920618497707512690842463776457475401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082P04U * q11EdgeS000G036082P04U) = N3.frac (109652920618497707512690842463776457475401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04U ^ 2) = (q11EdgeS000G036082P04U * q11EdgeS000G036082P04U) := pow_two q11EdgeS000G036082P04U
  have hBridge8 : (q11EdgeS000G036082P04U ^ 2) = N3.frac (109652920618497707512690842463776457475401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((109652920618497707512690842463776457475401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (109817404551594840773590842463776457475401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082P04U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (109817404551594840773590842463776457475401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082P04LogArgument = N3.frac (109817404551594840773590842463776457475401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109817404551594840773590842463776457475401 : Int) * 40062755638585110169598444740410025000000 = (109817404551594840773590842463776457475401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082P04U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082P04AtanArgument_exact : q11EdgeS000G036082P04U / q11EdgeS000G036082Y = q11EdgeS000G036082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G036082P04U = N3.frac (331138823786184436451) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (331138823786184436451 : Int) * 40031365521843049 * (12825128970000000000 : Int) = (331138823786184436451 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082P04U / q11EdgeS000G036082Y) = N3.frac (331138823786184436451) (12825128970000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082P04AtanArgument = N3.frac (331138823786184436451) (12825128970000000000) := rfl
  have hInt10 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (331138823786184436451 : Int) * 12825128970000000000 = (331138823786184436451 : Int) * 12825128970000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082P04U / q11EdgeS000G036082Y) = q11EdgeS000G036082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082P04LogK : Int := 2
def q11EdgeS000G036082P04LogDown : Rat := ((753477333947 : Rat) / 1099511627776)
def q11EdgeS000G036082P04LogUp : Rat := ((188369333487 : Rat) / 274877906944)
def q11EdgeS000G036082P04LogY : Rat := ((-346034293829 : Rat) / 1852988961723)
theorem q11EdgeS000G036082P04LogK_exact : logRed q11EdgeS000G036082P04LogArgument = q11EdgeS000G036082P04LogK := by
  have hBridge1 : q11EdgeS000G036082P04LogArgument = N3.frac (109817404551594840773590842463776457475401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11936262517011993806869741079271841315399 : Int) * 109817404551594840773590842463776457475401 + (32718901852130246044403385077621132567381 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082P04LogArgument.num = (109817404551594840773590842463776457475401 : Int) ∧ q11EdgeS000G036082P04LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (-11936262517011993806869741079271841315399) (32718901852130246044403385077621132567381) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 109817404551594840773590842463776457475401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (109817404551594840773590842463776457475401 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 109817404551594840773590842463776457475401 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160251022554340440678393778961640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109817404551594840773590842463776457475401 : Int) * 1 * (160251022554340440678393778961640100000000 : Int) = (109817404551594840773590842463776457475401 : Int) * 40062755638585110169598444740410025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082P04LogArgument / pow2z (2 : Int)) = N3.frac (109817404551594840773590842463776457475401) (160251022554340440678393778961640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160251022554340440678393778961640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160251022554340440678393778961640099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (109817404551594840773590842463776457475401 : Int) * 3 ≤ (4 : Int) * 160251022554340440678393778961640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311551876562577240392802588455231027573797 rfl
  have hBridge42 : (q11EdgeS000G036082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160251022554340440678393778961640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160251022554340440678393778961640099999999 rfl
  have hInt45 : (2 : Int) * 160251022554340440678393778961640100000000 ≤ (109817404551594840773590842463776457475401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8950168546103640963984969468049172426203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G036082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 109817404551594840773590842463776457475401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G036082P04LogDown_exact : rdn (q11EdgeS000G036082P04LogArgument / pow2z q11EdgeS000G036082P04LogK) = q11EdgeS000G036082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P04LogArgument = N3.frac (109817404551594840773590842463776457475401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160251022554340440678393778961640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109817404551594840773590842463776457475401 : Int) * 1 * (160251022554340440678393778961640100000000 : Int) = (109817404551594840773590842463776457475401 : Int) * 40062755638585110169598444740410025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P04LogArgument / pow2z q11EdgeS000G036082P04LogK) = N3.frac (109817404551594840773590842463776457475401) (160251022554340440678393778961640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160251022554340440678393778961640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753477333947 : Int) * 160251022554340440678393778961640100000000 ≤ (109817404551594840773590842463776457475401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134553580453149651707034544438522288338176 rfl
  have hInt18 : (109817404551594840773590842463776457475401 : Int) * 1099511627776 < ((753477333947 : Int)+1) * 160251022554340440678393778961640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25697442101190788971359234523117811661823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082P04LogArgument / pow2z q11EdgeS000G036082P04LogK)) = N3.frac (753477333947) 1099511627776 := root129_rdn_cert (753477333947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P04LogDown = N3.frac (753477333947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753477333947 : Int) * 1099511627776 = (753477333947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082P04LogArgument / pow2z q11EdgeS000G036082P04LogK)) = q11EdgeS000G036082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P04LogUp_exact : rup (q11EdgeS000G036082P04LogArgument / pow2z q11EdgeS000G036082P04LogK) = q11EdgeS000G036082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P04LogArgument = N3.frac (109817404551594840773590842463776457475401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160251022554340440678393778961640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109817404551594840773590842463776457475401 : Int) * 1 * (160251022554340440678393778961640100000000 : Int) = (109817404551594840773590842463776457475401 : Int) * 40062755638585110169598444740410025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P04LogArgument / pow2z q11EdgeS000G036082P04LogK) = N3.frac (109817404551594840773590842463776457475401) (160251022554340440678393778961640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160251022554340440678393778961640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753477333948 : Int)-1) * 160251022554340440678393778961640100000000 < (109817404551594840773590842463776457475401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134553580453149651707034544438522288338175 rfl
  have hInt18 : (109817404551594840773590842463776457475401 : Int) * 1099511627776 ≤ (753477333948 : Int) * 160251022554340440678393778961640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25697442101190788971359234523117811661824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082P04LogArgument / pow2z q11EdgeS000G036082P04LogK)) = N3.frac (753477333948) 1099511627776 := root129_rup_cert (753477333948 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P04LogUp = N3.frac (188369333487) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753477333948 : Int) * 274877906944 = (188369333487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082P04LogArgument / pow2z q11EdgeS000G036082P04LogK)) = q11EdgeS000G036082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P04LogY_exact : logCoordinate q11EdgeS000G036082P04LogDown = q11EdgeS000G036082P04LogY := by
  have hBridge1 : q11EdgeS000G036082P04LogDown = N3.frac (753477333947) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753477333947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346034293829 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082P04LogDown - (1 : Rat)) = N3.frac (-346034293829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753477333947 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852988961723 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082P04LogDown + (1 : Rat)) = N3.frac (1852988961723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346034293829 : Int) * 1099511627776 * (1852988961723 : Int) = (-346034293829 : Int) * 1099511627776 * (1852988961723 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082P04LogDown - (1 : Rat)) / (q11EdgeS000G036082P04LogDown + (1 : Rat))) = N3.frac (-346034293829) (1852988961723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082P04LogDown = ((q11EdgeS000G036082P04LogDown - (1 : Rat)) / (q11EdgeS000G036082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082P04LogDown = N3.frac (-346034293829) (1852988961723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt23 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346034293829 : Int) * 1852988961723 = (-346034293829 : Int) * 1852988961723 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082P04LogDown = q11EdgeS000G036082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082P04LogH0 : Rat := ((8853115738047406555421951944645662173503185920027781923503311965951435892306501351511200030541984281670227868104684972054268 : Rat) / 8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565)
def q11EdgeS000G036082P04LogH1 : Rat := ((867609056639481548283766649287052050018365232698151409654147750022188307124673107680079045540414783 : Rat) / 2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485)
def q11EdgeS000G036082P04LogH2 : Rat := ((152225810334911649325106466488847788741929608931823141411525606933833535968 : Rat) / 742127334601924246156114018805672846690135477211778457099346736473472348965)
def q11EdgeS000G036082P04LogH3 : Rat := ((44433711926679857842774864976094712586285716884845 : Rat) / 302594339335390136138726926449797453253595557656319)
def q11EdgeS000G036082P04LogH4 : Rat := ((1438774318795989241398044 : Rat) / 12589749671646699050138673)
def q11EdgeS000G036082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P04LogP1 : Rat := ((119739732505734707481241 : Rat) / 3433568092267281559128729)
def q11EdgeS000G036082P04LogP2 : Rat := ((14337603540544900929571979085960401494366900081 : Rat) / 11789389844235979330080269861680420256633593155441)
def q11EdgeS000G036082P04LogP3 : Rat := ((1716780812718121303832980407878984584244352376032394230513432628880521 : Rat) / 40479672796468595244878946480309428001280116938824279478146185625825764489)
def q11EdgeS000G036082P04LogP4 : Rat := ((205566875285845678593857913078392040442856260658106894083857745853615786578016857697437806561 : Rat) / 138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481)
def q11EdgeS000G036082P04LogP5 : Rat := ((24614522658766888488706597498402521796079612517982388286757419004183915860589565820121142961547796019022680094222201 : Rat) / 477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649)
def q11EdgeS000G036082P04LogP6 : Rat := ((2947336358917093094733463841055928466001915468897220931298776679702546765522155514158054635711583585512848462538325543986822806853693231441 : Rat) / 1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121)
theorem q11EdgeS000G036082P04LogH6_exact : hsum (q11EdgeS000G036082P04LogY ^ 2) 6 0 = q11EdgeS000G036082P04LogH6 := by
  have hBridge1 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt2 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge6 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge8 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082P04LogH5_exact : hsum (q11EdgeS000G036082P04LogY ^ 2) 5 1 = q11EdgeS000G036082P04LogH5 := by
  have hBridge1 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt2 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge6 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge8 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119739732505734707481241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3433568092267281559128729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH6)) = q11EdgeS000G036082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 5 0 q11EdgeS000G036082P04LogH6 q11EdgeS000G036082P04LogH5 q11EdgeS000G036082P04LogH6_exact hBridge32
theorem q11EdgeS000G036082P04LogH4_exact : hsum (q11EdgeS000G036082P04LogY ^ 2) 4 2 = q11EdgeS000G036082P04LogH4 := by
  have hBridge1 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt2 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge6 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge8 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P04LogH4 = N3.frac (1438774318795989241398044) (12589749671646699050138673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37769249014940097150416019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119739732505734707481241 : Int) * (1 : Int) * (37769249014940097150416019 : Int) = (119739732505734707481241 : Int) * 3433568092267281559128729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH5) = N3.frac (119739732505734707481241) (37769249014940097150416019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37769249014940097150416019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12589749671646699050138673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37769249014940097150416019 + (119739732505734707481241 : Int) * 9) * (12589749671646699050138673 : Int) = (1438774318795989241398044 : Int) * 9 * 37769249014940097150416019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH5)) = N3.frac (1438774318795989241398044) (12589749671646699050138673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12589749671646699050138673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12589749671646699050138673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1438774318795989241398044 : Int) * 12589749671646699050138673 = (1438774318795989241398044 : Int) * 12589749671646699050138673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH5)) = q11EdgeS000G036082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 4 1 q11EdgeS000G036082P04LogH5 q11EdgeS000G036082P04LogH4 q11EdgeS000G036082P04LogH5_exact hBridge32
theorem q11EdgeS000G036082P04LogH3_exact : hsum (q11EdgeS000G036082P04LogY ^ 2) 3 3 = q11EdgeS000G036082P04LogH3 := by
  have hBridge1 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt2 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge6 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge8 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P04LogH3 = N3.frac (44433711926679857842774864976094712586285716884845) (302594339335390136138726926449797453253595557656319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P04LogH4 = N3.frac (1438774318795989241398044) (12589749671646699050138673) := rfl
  have hInt19 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12589749671646699050138673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43227762762198590876960989492828207607656508236617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119739732505734707481241 : Int) * (1438774318795989241398044 : Int) * (43227762762198590876960989492828207607656508236617 : Int) = (172278452068752423687696497609500711232744092604 : Int) * 3433568092267281559128729 * 12589749671646699050138673 := rfl
  have hBridge23 : ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH4) = N3.frac (172278452068752423687696497609500711232744092604) (43227762762198590876960989492828207607656508236617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43227762762198590876960989492828207607656508236617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (302594339335390136138726926449797453253595557656319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43227762762198590876960989492828207607656508236617 + (172278452068752423687696497609500711232744092604 : Int) * 7) * (302594339335390136138726926449797453253595557656319 : Int) = (44433711926679857842774864976094712586285716884845 : Int) * 7 * 43227762762198590876960989492828207607656508236617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH4)) = N3.frac (44433711926679857842774864976094712586285716884845) (302594339335390136138726926449797453253595557656319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (302594339335390136138726926449797453253595557656319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302594339335390136138726926449797453253595557656319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44433711926679857842774864976094712586285716884845 : Int) * 302594339335390136138726926449797453253595557656319 = (44433711926679857842774864976094712586285716884845 : Int) * 302594339335390136138726926449797453253595557656319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH4)) = q11EdgeS000G036082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 3 2 q11EdgeS000G036082P04LogH4 q11EdgeS000G036082P04LogH3 q11EdgeS000G036082P04LogH4_exact hBridge32
theorem q11EdgeS000G036082P04LogH2_exact : hsum (q11EdgeS000G036082P04LogY ^ 2) 2 4 = q11EdgeS000G036082P04LogH2 := by
  have hBridge1 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt2 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge6 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge8 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P04LogH2 = N3.frac (152225810334911649325106466488847788741929608931823141411525606933833535968) (742127334601924246156114018805672846690135477211778457099346736473472348965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P04LogH3 = N3.frac (44433711926679857842774864976094712586285716884845) (302594339335390136138726926449797453253595557656319) := rfl
  have hInt19 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302594339335390136138726926449797453253595557656319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148425466920384849231222803761134569338027095442355691419869347294694469793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119739732505734707481241 : Int) * (44433711926679857842774864976094712586285716884845 : Int) * (148425466920384849231222803761134569338027095442355691419869347294694469793 : Int) = (760068682905360018776732545542643880780502697893489998331251927827813235 : Int) * 3433568092267281559128729 * 302594339335390136138726926449797453253595557656319 := rfl
  have hBridge23 : ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH3) = N3.frac (760068682905360018776732545542643880780502697893489998331251927827813235) (148425466920384849231222803761134569338027095442355691419869347294694469793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148425466920384849231222803761134569338027095442355691419869347294694469793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (742127334601924246156114018805672846690135477211778457099346736473472348965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148425466920384849231222803761134569338027095442355691419869347294694469793 + (760068682905360018776732545542643880780502697893489998331251927827813235 : Int) * 5) * (742127334601924246156114018805672846690135477211778457099346736473472348965 : Int) = (152225810334911649325106466488847788741929608931823141411525606933833535968 : Int) * 5 * 148425466920384849231222803761134569338027095442355691419869347294694469793 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH3)) = N3.frac (152225810334911649325106466488847788741929608931823141411525606933833535968) (742127334601924246156114018805672846690135477211778457099346736473472348965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (742127334601924246156114018805672846690135477211778457099346736473472348965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (742127334601924246156114018805672846690135477211778457099346736473472348965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152225810334911649325106466488847788741929608931823141411525606933833535968 : Int) * 742127334601924246156114018805672846690135477211778457099346736473472348965 = (152225810334911649325106466488847788741929608931823141411525606933833535968 : Int) * 742127334601924246156114018805672846690135477211778457099346736473472348965 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH3)) = q11EdgeS000G036082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 2 3 q11EdgeS000G036082P04LogH3 q11EdgeS000G036082P04LogH2 q11EdgeS000G036082P04LogH3_exact hBridge32
theorem q11EdgeS000G036082P04LogH1_exact : hsum (q11EdgeS000G036082P04LogY ^ 2) 1 5 = q11EdgeS000G036082P04LogH1 := by
  have hBridge1 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt2 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge6 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge8 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P04LogH1 = N3.frac (867609056639481548283766649287052050018365232698151409654147750022188307124673107680079045540414783) (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P04LogH2 = N3.frac (152225810334911649325106466488847788741929608931823141411525606933833535968) (742127334601924246156114018805672846690135477211778457099346736473472348965) := rfl
  have hInt19 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (742127334601924246156114018805672846690135477211778457099346736473472348965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119739732505734707481241 : Int) * (152225810334911649325106466488847788741929608931823141411525606933833535968 : Int) * (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 : Int) = (18227477809971026794687645202544298819157584782918577313729284214931538971124146881995426058776288 : Int) * 3433568092267281559128729 * 742127334601924246156114018805672846690135477211778457099346736473472348965 := rfl
  have hBridge23 : ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH2) = N3.frac (18227477809971026794687645202544298819157584782918577313729284214931538971124146881995426058776288) (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 + (18227477809971026794687645202544298819157584782918577313729284214931538971124146881995426058776288 : Int) * 3) * (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 : Int) = (867609056639481548283766649287052050018365232698151409654147750022188307124673107680079045540414783 : Int) * 3 * 2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH2)) = N3.frac (867609056639481548283766649287052050018365232698151409654147750022188307124673107680079045540414783) (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (867609056639481548283766649287052050018365232698151409654147750022188307124673107680079045540414783 : Int) * 2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 = (867609056639481548283766649287052050018365232698151409654147750022188307124673107680079045540414783 : Int) * 2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH2)) = q11EdgeS000G036082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 1 4 q11EdgeS000G036082P04LogH2 q11EdgeS000G036082P04LogH1 q11EdgeS000G036082P04LogH2_exact hBridge32
theorem q11EdgeS000G036082P04LogH0_exact : hsum (q11EdgeS000G036082P04LogY ^ 2) 0 6 = q11EdgeS000G036082P04LogH0 := by
  have hBridge1 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt2 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge6 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge8 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P04LogH0 = N3.frac (8853115738047406555421951944645662173503185920027781923503311965951435892306501351511200030541984281670227868104684972054268) (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P04LogH1 = N3.frac (867609056639481548283766649287052050018365232698151409654147750022188307124673107680079045540414783) (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485) := rfl
  have hInt19 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119739732505734707481241 : Int) * (867609056639481548283766649287052050018365232698151409654147750022188307124673107680079045540414783 : Int) * (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 : Int) = (103887276361564353678086934015607422550436821520731787867884389828028288174194412872170296344174098131548402893888331585703 : Int) * 3433568092267281559128729 * 2548144736488531564467237012253523253597622943745698497021255397421770304460646882394250858444915485 := rfl
  have hBridge23 : ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH1) = N3.frac (103887276361564353678086934015607422550436821520731787867884389828028288174194412872170296344174098131548402893888331585703) (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 + (103887276361564353678086934015607422550436821520731787867884389828028288174194412872170296344174098131548402893888331585703 : Int) * 1) * (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 : Int) = (8853115738047406555421951944645662173503185920027781923503311965951435892306501351511200030541984281670227868104684972054268 : Int) * 1 * 8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH1)) = N3.frac (8853115738047406555421951944645662173503185920027781923503311965951435892306501351511200030541984281670227868104684972054268) (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8853115738047406555421951944645662173503185920027781923503311965951435892306501351511200030541984281670227868104684972054268 : Int) * 8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 = (8853115738047406555421951944645662173503185920027781923503311965951435892306501351511200030541984281670227868104684972054268 : Int) * 8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P04LogY ^ 2) * q11EdgeS000G036082P04LogH1)) = q11EdgeS000G036082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 0 5 q11EdgeS000G036082P04LogH1 q11EdgeS000G036082P04LogH0 q11EdgeS000G036082P04LogH1_exact hBridge32
theorem q11EdgeS000G036082P04LogP0_exact : (q11EdgeS000G036082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P04LogP0 := by
  have hBridge1 : q11EdgeS000G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082P04LogP1_exact : (q11EdgeS000G036082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P04LogP1 := by
  have hBridge1 : q11EdgeS000G036082P04LogP1 = N3.frac (119739732505734707481241) (3433568092267281559128729) := rfl
  have hBridge2 : q11EdgeS000G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt4 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge8 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge10 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119739732505734707481241 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1 * 3433568092267281559128729 := rfl
  have hBridge15 : (q11EdgeS000G036082P04LogP0 * (q11EdgeS000G036082P04LogY ^ 2)) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119739732505734707481241 : Int) * 3433568092267281559128729 = (119739732505734707481241 : Int) * 3433568092267281559128729 := rfl
  have hBridge19 : (q11EdgeS000G036082P04LogP0 * (q11EdgeS000G036082P04LogY ^ 2)) = q11EdgeS000G036082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 0 q11EdgeS000G036082P04LogP0 q11EdgeS000G036082P04LogP1 q11EdgeS000G036082P04LogP0_exact hBridge19
theorem q11EdgeS000G036082P04LogP2_exact : (q11EdgeS000G036082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P04LogP2 := by
  have hBridge1 : q11EdgeS000G036082P04LogP2 = N3.frac (14337603540544900929571979085960401494366900081) (11789389844235979330080269861680420256633593155441) := rfl
  have hBridge2 : q11EdgeS000G036082P04LogP1 = N3.frac (119739732505734707481241) (3433568092267281559128729) := rfl
  have hBridge3 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt4 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge8 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge10 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge9.trans hBridge8
  have hInt11 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11789389844235979330080269861680420256633593155441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119739732505734707481241 : Int) * (119739732505734707481241 : Int) * (11789389844235979330080269861680420256633593155441 : Int) = (14337603540544900929571979085960401494366900081 : Int) * 3433568092267281559128729 * 3433568092267281559128729 := rfl
  have hBridge15 : (q11EdgeS000G036082P04LogP1 * (q11EdgeS000G036082P04LogY ^ 2)) = N3.frac (14337603540544900929571979085960401494366900081) (11789389844235979330080269861680420256633593155441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11789389844235979330080269861680420256633593155441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11789389844235979330080269861680420256633593155441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14337603540544900929571979085960401494366900081 : Int) * 11789389844235979330080269861680420256633593155441 = (14337603540544900929571979085960401494366900081 : Int) * 11789389844235979330080269861680420256633593155441 := rfl
  have hBridge19 : (q11EdgeS000G036082P04LogP1 * (q11EdgeS000G036082P04LogY ^ 2)) = q11EdgeS000G036082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 1 q11EdgeS000G036082P04LogP1 q11EdgeS000G036082P04LogP2 q11EdgeS000G036082P04LogP1_exact hBridge19
theorem q11EdgeS000G036082P04LogP3_exact : (q11EdgeS000G036082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P04LogP3 := by
  have hBridge1 : q11EdgeS000G036082P04LogP3 = N3.frac (1716780812718121303832980407878984584244352376032394230513432628880521) (40479672796468595244878946480309428001280116938824279478146185625825764489) := rfl
  have hBridge2 : q11EdgeS000G036082P04LogP2 = N3.frac (14337603540544900929571979085960401494366900081) (11789389844235979330080269861680420256633593155441) := rfl
  have hBridge3 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt4 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge8 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge10 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge9.trans hBridge8
  have hInt11 : (11789389844235979330080269861680420256633593155441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40479672796468595244878946480309428001280116938824279478146185625825764489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14337603540544900929571979085960401494366900081 : Int) * (119739732505734707481241 : Int) * (40479672796468595244878946480309428001280116938824279478146185625825764489 : Int) = (1716780812718121303832980407878984584244352376032394230513432628880521 : Int) * 11789389844235979330080269861680420256633593155441 * 3433568092267281559128729 := rfl
  have hBridge15 : (q11EdgeS000G036082P04LogP2 * (q11EdgeS000G036082P04LogY ^ 2)) = N3.frac (1716780812718121303832980407878984584244352376032394230513432628880521) (40479672796468595244878946480309428001280116938824279478146185625825764489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40479672796468595244878946480309428001280116938824279478146185625825764489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40479672796468595244878946480309428001280116938824279478146185625825764489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1716780812718121303832980407878984584244352376032394230513432628880521 : Int) * 40479672796468595244878946480309428001280116938824279478146185625825764489 = (1716780812718121303832980407878984584244352376032394230513432628880521 : Int) * 40479672796468595244878946480309428001280116938824279478146185625825764489 := rfl
  have hBridge19 : (q11EdgeS000G036082P04LogP2 * (q11EdgeS000G036082P04LogY ^ 2)) = q11EdgeS000G036082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 2 q11EdgeS000G036082P04LogP2 q11EdgeS000G036082P04LogP3 q11EdgeS000G036082P04LogP2_exact hBridge19
theorem q11EdgeS000G036082P04LogP4_exact : (q11EdgeS000G036082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P04LogP4 := by
  have hBridge1 : q11EdgeS000G036082P04LogP4 = N3.frac (205566875285845678593857913078392040442856260658106894083857745853615786578016857697437806561) (138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481) := rfl
  have hBridge2 : q11EdgeS000G036082P04LogP3 = N3.frac (1716780812718121303832980407878984584244352376032394230513432628880521) (40479672796468595244878946480309428001280116938824279478146185625825764489) := rfl
  have hBridge3 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt4 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge8 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge10 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge9.trans hBridge8
  have hInt11 : (40479672796468595244878946480309428001280116938824279478146185625825764489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1716780812718121303832980407878984584244352376032394230513432628880521 : Int) * (119739732505734707481241 : Int) * (138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481 : Int) = (205566875285845678593857913078392040442856260658106894083857745853615786578016857697437806561 : Int) * 40479672796468595244878946480309428001280116938824279478146185625825764489 * 3433568092267281559128729 := rfl
  have hBridge15 : (q11EdgeS000G036082P04LogP3 * (q11EdgeS000G036082P04LogY ^ 2)) = N3.frac (205566875285845678593857913078392040442856260658106894083857745853615786578016857697437806561) (138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205566875285845678593857913078392040442856260658106894083857745853615786578016857697437806561 : Int) * 138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481 = (205566875285845678593857913078392040442856260658106894083857745853615786578016857697437806561 : Int) * 138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481 := rfl
  have hBridge19 : (q11EdgeS000G036082P04LogP3 * (q11EdgeS000G036082P04LogY ^ 2)) = q11EdgeS000G036082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 3 q11EdgeS000G036082P04LogP3 q11EdgeS000G036082P04LogP4 q11EdgeS000G036082P04LogP3_exact hBridge19
theorem q11EdgeS000G036082P04LogP5_exact : (q11EdgeS000G036082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P04LogP5 := by
  have hBridge1 : q11EdgeS000G036082P04LogP5 = N3.frac (24614522658766888488706597498402521796079612517982388286757419004183915860589565820121142961547796019022680094222201) (477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649) := rfl
  have hBridge2 : q11EdgeS000G036082P04LogP4 = N3.frac (205566875285845678593857913078392040442856260658106894083857745853615786578016857697437806561) (138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481) := rfl
  have hBridge3 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt4 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge8 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge10 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge9.trans hBridge8
  have hInt11 : (138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205566875285845678593857913078392040442856260658106894083857745853615786578016857697437806561 : Int) * (119739732505734707481241 : Int) * (477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649 : Int) = (24614522658766888488706597498402521796079612517982388286757419004183915860589565820121142961547796019022680094222201 : Int) * 138989712899374448970940200668373995650779433295219918019341203495732925697853466312413683187904481 * 3433568092267281559128729 := rfl
  have hBridge15 : (q11EdgeS000G036082P04LogP4 * (q11EdgeS000G036082P04LogY ^ 2)) = N3.frac (24614522658766888488706597498402521796079612517982388286757419004183915860589565820121142961547796019022680094222201) (477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24614522658766888488706597498402521796079612517982388286757419004183915860589565820121142961547796019022680094222201 : Int) * 477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649 = (24614522658766888488706597498402521796079612517982388286757419004183915860589565820121142961547796019022680094222201 : Int) * 477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649 := rfl
  have hBridge19 : (q11EdgeS000G036082P04LogP4 * (q11EdgeS000G036082P04LogY ^ 2)) = q11EdgeS000G036082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 4 q11EdgeS000G036082P04LogP4 q11EdgeS000G036082P04LogP5 q11EdgeS000G036082P04LogP4_exact hBridge19
theorem q11EdgeS000G036082P04LogP6_exact : (q11EdgeS000G036082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P04LogP6 := by
  have hBridge1 : q11EdgeS000G036082P04LogP6 = N3.frac (2947336358917093094733463841055928466001915468897220931298776679702546765522155514158054635711583585512848462538325543986822806853693231441) (1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121) := rfl
  have hBridge2 : q11EdgeS000G036082P04LogP5 = N3.frac (24614522658766888488706597498402521796079612517982388286757419004183915860589565820121142961547796019022680094222201) (477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649) := rfl
  have hBridge3 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hInt4 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge8 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge10 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge9.trans hBridge8
  have hInt11 : (477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24614522658766888488706597498402521796079612517982388286757419004183915860589565820121142961547796019022680094222201 : Int) * (119739732505734707481241 : Int) * (1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121 : Int) = (2947336358917093094733463841055928466001915468897220931298776679702546765522155514158054635711583585512848462538325543986822806853693231441 : Int) * 477230643364682301913301727852548440961059041736748189216477867788549505679944014834856167319880555465746152647861634934649 * 3433568092267281559128729 := rfl
  have hBridge15 : (q11EdgeS000G036082P04LogP5 * (q11EdgeS000G036082P04LogY ^ 2)) = N3.frac (2947336358917093094733463841055928466001915468897220931298776679702546765522155514158054635711583585512848462538325543986822806853693231441) (1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2947336358917093094733463841055928466001915468897220931298776679702546765522155514158054635711583585512848462538325543986822806853693231441 : Int) * 1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121 = (2947336358917093094733463841055928466001915468897220931298776679702546765522155514158054635711583585512848462538325543986822806853693231441 : Int) * 1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121 := rfl
  have hBridge19 : (q11EdgeS000G036082P04LogP5 * (q11EdgeS000G036082P04LogY ^ 2)) = q11EdgeS000G036082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04LogY ^ 2) 5 q11EdgeS000G036082P04LogP5 q11EdgeS000G036082P04LogP6 q11EdgeS000G036082P04LogP5_exact hBridge19
def q11EdgeS000G036082P04LogPositive : QI := ⟨((554358320971 : Rat) / 549755813888), ((1108716643475 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082P04LogPositive_exact : logPos q11EdgeS000G036082P04LogArgument q11EdgeS000G036082P04LogK = q11EdgeS000G036082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082P04LogArgument q11EdgeS000G036082P04LogK q11EdgeS000G036082P04LogDown q11EdgeS000G036082P04LogUp q11EdgeS000G036082P04LogY q11EdgeS000G036082P04LogH0 q11EdgeS000G036082P04LogP6 q11EdgeS000G036082P04LogPositive
    q11EdgeS000G036082P04LogDown_exact q11EdgeS000G036082P04LogUp_exact q11EdgeS000G036082P04LogY_exact q11EdgeS000G036082P04LogH0_exact q11EdgeS000G036082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P04LogDown = N3.frac (753477333947) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082P04LogUp = N3.frac (188369333487) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G036082P04LogY = N3.frac (-346034293829) (1852988961723) := rfl
  have hBridge7 : q11EdgeS000G036082P04LogH0 = N3.frac (8853115738047406555421951944645662173503185920027781923503311965951435892306501351511200030541984281670227868104684972054268) (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565) := rfl
  have hBridge8 : q11EdgeS000G036082P04LogP6 = N3.frac (2947336358917093094733463841055928466001915468897220931298776679702546765522155514158054635711583585512848462538325543986822806853693231441) (1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753477333947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753477333946 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852988961723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852988961722 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346034293829 : Int) * 1 < (0 : Int) * 1852988961723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346034293828 rfl
  have hBridge16 : q11EdgeS000G036082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082P04LogY) = N3.frac (346034293829) (1852988961723) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346034293829) (1852988961723))
  have hInt18 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346034293829 : Int) * (8853115738047406555421951944645662173503185920027781923503311965951435892306501351511200030541984281670227868104684972054268 : Int) * (16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 : Int) = (-3063481652601640474730300492290235007836272214918509185960679853880690811102844689195812204552958763044175128993120816951307226845512172 : Int) * 1852988961723 * 8749228461685842201743865010630054750952749098507050135635427576123407604132306938639029734197810183538679465210796640468565 := rfl
  have hBridge22 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0) = N3.frac (-3063481652601640474730300492290235007836272214918509185960679853880690811102844689195812204552958763044175128993120816951307226845512172) (16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3063481652601640474730300492290235007836272214918509185960679853880690811102844689195812204552958763044175128993120816951307226845512172 : Int) * (16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 : Int) = (-6126963305203280949460600984580470015672544429837018371921359707761381622205689378391624409105917526088350257986241633902614453691024344 : Int) * 1 * 16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) = N3.frac (-6126963305203280949460600984580470015672544429837018371921359707761381622205689378391624409105917526088350257986241633902614453691024344) (16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3036314957327224126852535538736543505085490629657445811054349596926586036908864688077318453201395334169578121669425297079770880513087490078188209847482005981483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346034293829 : Int) * (2947336358917093094733463841055928466001915468897220931298776679702546765522155514158054635711583585512848462538325543986822806853693231441 : Int) * (3036314957327224126852535538736543505085490629657445811054349596926586036908864688077318453201395334169578121669425297079770880513087490078188209847482005981483 : Int) = (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589 : Int) * 1852988961723 * 1638603909709159621989142077807766164469058427783216873555397180450895236306195907352703766153408029526120914825050528545085783905536428241293431121 := rfl
  have hBridge32 : ((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) = N3.frac (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589) (3036314957327224126852535538736543505085490629657445811054349596926586036908864688077318453201395334169578121669425297079770880513087490078188209847482005981483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852988961723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346034293829 : Int) * (-346034293829 : Int) * (3433568092267281559128729 : Int) = (119739732505734707481241 : Int) * 1852988961723 * 1852988961723 := rfl
  have hBridge37 : (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) = N3.frac (119739732505734707481241) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082P04LogY ^ 2) = (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogY) := pow_two q11EdgeS000G036082P04LogY
  have hBridge39 : (q11EdgeS000G036082P04LogY ^ 2) = N3.frac (119739732505734707481241) (3433568092267281559128729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3433568092267281559128729 - (119739732505734707481241 : Int) * 1) * (3433568092267281559128729 : Int) = (3313828359761546851647488 : Int) * 1 * 3433568092267281559128729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2)) = N3.frac (3313828359761546851647488) (3433568092267281559128729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3036314957327224126852535538736543505085490629657445811054349596926586036908864688077318453201395334169578121669425297079770880513087490078188209847482005981483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3433568092267281559128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2930428738960880548749743779528884718772724127369829736756789485485950321780913922812732400951754953257816904796846550714335124123325041846879580021557114699776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3313828359761546851647488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589 : Int) * 3433568092267281559128729 * (2930428738960880548749743779528884718772724127369829736756789485485950321780913922812732400951754953257816904796846550714335124123325041846879580021557114699776 : Int) = (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589 : Int) * 3036314957327224126852535538736543505085490629657445811054349596926586036908864688077318453201395334169578121669425297079770880513087490078188209847482005981483 * (3313828359761546851647488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))) = N3.frac (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589) (2930428738960880548749743779528884718772724127369829736756789485485950321780913922812732400951754953257816904796846550714335124123325041846879580021557114699776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2930428738960880548749743779528884718772724127369829736756789485485950321780913922812732400951754953257816904796846550714335124123325041846879580021557114699776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1465214369480440274374871889764442359386362063684914868378394742742975160890456961406366200475877476628908452398423275357167562061662520923439790010778557349888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589 : Int) * (1465214369480440274374871889764442359386362063684914868378394742742975160890456961406366200475877476628908452398423275357167562061662520923439790010778557349888 : Int) = (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589 : Int) * 1 * 2930428738960880548749743779528884718772724127369829736756789485485950321780913922812732400951754953257816904796846550714335124123325041846879580021557114699776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2)))) = N3.frac (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589) (1465214369480440274374871889764442359386362063684914868378394742742975160890456961406366200475877476628908452398423275357167562061662520923439790010778557349888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G036082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G036082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G036082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188369333487 : Int) * 1099511627776 - (753477333947 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G036082P04LogUp - q11EdgeS000G036082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753477333947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753477333947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753477333947 : Int) = (1 : Int) * 1099511627776 * (753477333947 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082P04LogUp - q11EdgeS000G036082P04LogDown) / q11EdgeS000G036082P04LogDown) = N3.frac (1) (753477333947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1465214369480440274374871889764442359386362063684914868378394742742975160890456961406366200475877476628908452398423275357167562061662520923439790010778557349888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6126963305203280949460600984580470015672544429837018371921359707761381622205689378391624409105917526088350257986241633902614453691024344 : Int) * 1465214369480440274374871889764442359386362063684914868378394742742975160890456961406366200475877476628908452398423275357167562061662520923439790010778557349888 - (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589 : Int) * 16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495) * (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 : Int) = (-30455557196094831487999028342208383845715107187661338167393220233199027891538247900194286017511267230495293022005408747949581130914440692554905585719144300939203 : Int) * 16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 * 1465214369480440274374871889764442359386362063684914868378394742742975160890456961406366200475877476628908452398423275357167562061662520923439790010778557349888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))))) = N3.frac (-30455557196094831487999028342208383845715107187661338167393220233199027891538247900194286017511267230495293022005408747949581130914440692554905585719144300939203) (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-30455557196094831487999028342208383845715107187661338167393220233199027891538247900194286017511267230495293022005408747949581130914440692554905585719144300939203 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840) * (7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 : Int) = (7749696331715253404851636516716082325100397814788317726500732251161849680073644464721826275536572039603793172731411339458739340930058972485237568914858999723585320795165131181 : Int) * 80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))))) + ((q11EdgeS000G036082P04LogK : Rat) * L2.lo)) = N3.frac (7749696331715253404851636516716082325100397814788317726500732251161849680073644464721826275536572039603793172731411339458739340930058972485237568914858999723585320795165131181) (7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1465214369480440274374871889764442359386362063684914868378394742742975160890456961406366200475877476628908452398423275357167562061662520923439790010778557349888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6126963305203280949460600984580470015672544429837018371921359707761381622205689378391624409105917526088350257986241633902614453691024344 : Int) * 1465214369480440274374871889764442359386362063684914868378394742742975160890456961406366200475877476628908452398423275357167562061662520923439790010778557349888 + (1019879455634412396193546359214894104426912054241201258342569912172444087780307127795600847360857670928246352540737840461592507250969398662283495077589 : Int) * 16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495) * (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 : Int) = (-30455557083908091368213664760918284332076755700701012200861081815516337552569398244360501959995174020800949219898309968468418680139264894948271732867959842404413 : Int) * 16212223763096569227618180726032453511026577897075103080226597267136075601697846438549484377855324958295573728251454966151542783569737495 * 1465214369480440274374871889764442359386362063684914868378394742742975160890456961406366200475877476628908452398423275357167562061662520923439790010778557349888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))))) = N3.frac (-30455557083908091368213664760918284332076755700701012200861081815516337552569398244360501959995174020800949219898309968468418680139264894948271732867959842404413) (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753477333947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-30455557083908091368213664760918284332076755700701012200861081815516337552569398244360501959995174020800949219898309968468418680139264894948271732867959842404413 : Int) * 753477333947 + (1 : Int) * 80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840) * (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 : Int) = (-30455557083801138196975878418739847110403805545952340926690610358053959927688687966793409573393394653253222073941959934961505210170823044218732924021117018437693 : Int) * 80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 * 753477333947 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))))) + ((q11EdgeS000G036082P04LogUp - q11EdgeS000G036082P04LogDown) / q11EdgeS000G036082P04LogDown)) = N3.frac (-30455557083801138196975878418739847110403805545952340926690610358053959927688687966793409573393394653253222073941959934961505210170823044218732924021117018437693) (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30455557083801138196975878418739847110403805545952340926690610358053959927688687966793409573393394653253222073941959934961505210170823044218732924021117018437693 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840) * (7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 : Int) = (7749696342424414523471967661441060311006287092206748617560141364297226476736087945700086669806116912173523095037071142412197731214353502269007280745456892466036833790044438099 : Int) * 80586790321424215090617953937044329766249913502670317760811710850863633848975132877350141026173261214589964881913280144644215913391438650789188450592820654243840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))))) + ((q11EdgeS000G036082P04LogUp - q11EdgeS000G036082P04LogDown) / q11EdgeS000G036082P04LogDown)) + ((q11EdgeS000G036082P04LogK : Rat) * L2.hi)) = N3.frac (7749696342424414523471967661441060311006287092206748617560141364297226476736087945700086669806116912173523095037071142412197731214353502269007280745456892466036833790044438099) (7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108716641942 : Int) * 7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 ≤ (7749696331715253404851636516716082325100397814788317726500732251161849680073644464721826275536572039603793172731411339458739340930058972485237568914858999723585320795165131181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1869565650041751525958429851558512378145455741748327916382541480398751968128815599467839202848907868847485666754749363710764154896171564949321510425933998311156055537883283456 rfl
  have hInt115 : (7749696331715253404851636516716082325100397814788317726500732251161849680073644464721826275536572039603793172731411339458739340930058972485237568914858999723585320795165131181 : Int) * 1099511627776 < ((1108716641942 : Int)+1) * 7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5815789567074052678087624410320867825697652769477402766067916173682939187207100240428376333857373908972144468010234780942958218435989256086939900343797585688843944462116716543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))))) + ((q11EdgeS000G036082P04LogK : Rat) * L2.lo))) = N3.frac (1108716641942) 1099511627776 := root129_rdn_cert (1108716641942 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108716643475 : Int)-1) * 7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 < (7749696342424414523471967661441060311006287092206748617560141364297226476736087945700086669806116912173523095037071142412197731214353502269007280745456892466036833790044438099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2752546678319031192113281781498345449666604636421961506488100176671697769512527850564462310643463188164140169847486824377470060390942897783974023765467100064919557606761037823 rfl
  have hInt119 : (7749696342424414523471967661441060311006287092206748617560141364297226476736087945700086669806116912173523095037071142412197731214353502269007280745456892466036833790044438099 : Int) * 1099511627776 ≤ (1108716643475 : Int) * 7685355217115804204046054261879380203843108511225730682450457654081691155335915839896215536706281777819630134764984144653722373332160821036261410769731584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4932808538796773011932772480381034754176503874803769175962357477409993385823387989331753226062818589655489964917497320276252312941217923252287387004264483935080442393238962176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))))) + ((q11EdgeS000G036082P04LogUp - q11EdgeS000G036082P04LogDown) / q11EdgeS000G036082P04LogDown)) + ((q11EdgeS000G036082P04LogK : Rat) * L2.hi))) = N3.frac (1108716643475) 1099511627776 := root129_rup_cert (1108716643475 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082P04LogPositive.lo = N3.frac (554358320971) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G036082P04LogPositive.hi = N3.frac (1108716643475) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108716641942 : Int) * 549755813888 = (554358320971 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))))) + ((q11EdgeS000G036082P04LogK : Rat) * L2.lo))) = q11EdgeS000G036082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108716643475 : Int) * 1099511627776 = (1108716643475 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082P04LogY * q11EdgeS000G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P04LogY) * q11EdgeS000G036082P04LogP6) / ((1 : Rat) - (q11EdgeS000G036082P04LogY ^ 2))))) + ((q11EdgeS000G036082P04LogUp - q11EdgeS000G036082P04LogDown) / q11EdgeS000G036082P04LogDown)) + ((q11EdgeS000G036082P04LogK : Rat) * L2.hi))) = q11EdgeS000G036082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082P04LogValue : QI := ⟨((554358320971 : Rat) / 549755813888), ((1108716643475 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082P04LogValue_exact : logI q11EdgeS000G036082P04LogArgument = q11EdgeS000G036082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082P04LogArgument q11EdgeS000G036082P04LogK q11EdgeS000G036082P04LogPositive q11EdgeS000G036082P04LogValue q11EdgeS000G036082P04LogK_exact q11EdgeS000G036082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P04LogArgument = N3.frac (109817404551594840773590842463776457475401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (109817404551594840773590842463776457475401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109817404551594840773590842463776457475400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P04LogPositive.lo = N3.frac (554358320971) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G036082P04LogPositive.hi = N3.frac (1108716643475) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G036082P04LogValue.lo = N3.frac (554358320971) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G036082P04LogValue.hi = N3.frac (1108716643475) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554358320971 : Int) * 549755813888 = (554358320971 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G036082P04LogPositive.lo = q11EdgeS000G036082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108716643475 : Int) * 1099511627776 = (1108716643475 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G036082P04LogPositive.hi = q11EdgeS000G036082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082P04AtanMagnitude : Rat := ((331138823786184436451 : Rat) / 12825128970000000000)
def q11EdgeS000G036082P04AtanReduced : Rat := ((12825128970000000000 : Rat) / 331138823786184436451)
def q11EdgeS000G036082P04AtanRatio : Rat := ((12825128970000000000 : Rat) / 331138823786184436451)
def q11EdgeS000G036082P04AtanDown : Rat := ((21292245755 : Rat) / 549755813888)
def q11EdgeS000G036082P04AtanUp : Rat := ((42584491511 : Rat) / 1099511627776)
def q11EdgeS000G036082P04AtanIndex : Nat := 0
theorem q11EdgeS000G036082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082P04AtanArgument = q11EdgeS000G036082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082P04AtanArgument = N3.frac (331138823786184436451) (12825128970000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (0 : Int) * 12825128970000000000 ≤ (331138823786184436451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331138823786184436451 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082P04AtanMagnitude = N3.frac (331138823786184436451) (12825128970000000000) := rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (331138823786184436451 : Int) * 12825128970000000000 = (331138823786184436451 : Int) * 12825128970000000000 := rfl
  have hBridge11 : q11EdgeS000G036082P04AtanArgument = q11EdgeS000G036082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082P04AtanMagnitude = q11EdgeS000G036082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G036082P04AtanMagnitude = N3.frac (331138823786184436451) (12825128970000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (1 : Int) * 12825128970000000000 < (331138823786184436451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318313694816184436450 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12825128970000000000 * (331138823786184436451 : Int) = (12825128970000000000 : Int) * 1 * (331138823786184436451 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082P04AtanMagnitude) = N3.frac (12825128970000000000) (331138823786184436451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082P04AtanReduced = N3.frac (12825128970000000000) (331138823786184436451) := rfl
  have hInt14 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12825128970000000000 : Int) * 331138823786184436451 = (12825128970000000000 : Int) * 331138823786184436451 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082P04AtanMagnitude) = q11EdgeS000G036082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082P04AtanIndex_exact : atIdx q11EdgeS000G036082P04AtanReduced = q11EdgeS000G036082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G036082P04AtanReduced = N3.frac (12825128970000000000) (331138823786184436451) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (331138823786184436451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331138823786184436450 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12825128970000000000 : Int) * 8 < (1 : Int) * 331138823786184436451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228537792026184436450 rfl
  have hBridge13 : q11EdgeS000G036082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082P04AtanIndex]
theorem q11EdgeS000G036082P04AtanRatio_exact : (q11EdgeS000G036082P04AtanReduced - (q11EdgeS000G036082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082P04AtanReduced * ((q11EdgeS000G036082P04AtanIndex : Rat) / 4)) = q11EdgeS000G036082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G036082P04AtanReduced = N3.frac (12825128970000000000) (331138823786184436451) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12825128970000000000 : Int) * 1 - (0 : Int) * 331138823786184436451) * (331138823786184436451 : Int) = (12825128970000000000 : Int) * 331138823786184436451 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082P04AtanReduced - ((q11EdgeS000G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12825128970000000000) (331138823786184436451) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12825128970000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 331138823786184436451 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082P04AtanReduced * ((q11EdgeS000G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082P04AtanReduced * ((q11EdgeS000G036082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12825128970000000000 : Int) * 1 * (331138823786184436451 : Int) = (12825128970000000000 : Int) * 331138823786184436451 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P04AtanReduced - ((q11EdgeS000G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P04AtanReduced * ((q11EdgeS000G036082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12825128970000000000) (331138823786184436451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082P04AtanRatio = N3.frac (12825128970000000000) (331138823786184436451) := rfl
  have hInt35 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (331138823786184436451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12825128970000000000 : Int) * 331138823786184436451 = (12825128970000000000 : Int) * 331138823786184436451 := rfl
  have hBridge38 : ((q11EdgeS000G036082P04AtanReduced - ((q11EdgeS000G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P04AtanReduced * ((q11EdgeS000G036082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082P04AtanDown_exact : rdn q11EdgeS000G036082P04AtanRatio = q11EdgeS000G036082P04AtanDown := by
  have hBridge1 : q11EdgeS000G036082P04AtanRatio = N3.frac (12825128970000000000) (331138823786184436451) := rfl
  have hInt2 : 0 < (331138823786184436451 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42584491510 : Int) * 331138823786184436451 ≤ (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87677081378255968990 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 < ((42584491510 : Int)+1) * 331138823786184436451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243461742407928467460 rfl
  have hBridge5 : (rdn q11EdgeS000G036082P04AtanRatio) = N3.frac (42584491510) 1099511627776 := root129_rdn_cert (42584491510 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42584491510 : Int) * 549755813888 = (21292245755 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082P04AtanRatio) = q11EdgeS000G036082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082P04AtanUp_exact : rup q11EdgeS000G036082P04AtanRatio = q11EdgeS000G036082P04AtanUp := by
  have hBridge1 : q11EdgeS000G036082P04AtanRatio = N3.frac (12825128970000000000) (331138823786184436451) := rfl
  have hInt2 : 0 < (331138823786184436451 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42584491511 : Int)-1) * 331138823786184436451 < (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87677081378255968989 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 ≤ (42584491511 : Int) * 331138823786184436451 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243461742407928467461 rfl
  have hBridge5 : (rup q11EdgeS000G036082P04AtanRatio) = N3.frac (42584491511) 1099511627776 := root129_rup_cert (42584491511 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P04AtanUp = N3.frac (42584491511) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42584491511 : Int) * 1099511627776 = (42584491511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082P04AtanRatio) = q11EdgeS000G036082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082P04AtanH0 : Rat := ((158789523759368242252407625909270293813707816732802884321178304002246726125840940572299415801499437055015499115588432587 : Rat) / (63 * 2 ^ 390))
def q11EdgeS000G036082P04AtanH1 : Rat := ((175060155030444248838680571144302751813065073217685553618372302743188531128056837070149123981181 : Rat) / (63 * 2 ^ 312))
def q11EdgeS000G036082P04AtanH2 : Rat := ((1737378727805809151079547538570542639330398676180440970723480382770228967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS000G036082P04AtanH3 : Rat := ((821136711159836613496479570859265838683481958349 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G036082P04AtanH4 : Rat := ((301860524216055308251069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G036082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P04AtanP1 : Rat := ((453359729291315520025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G036082P04AtanP2 : Rat := ((205535044143094891508920878657436176000625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G036082P04AtanP3 : Rat := ((93181311972592085503675789463419391279110597275494496600015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G036082P04AtanP4 : Rat := ((42244654370903965665398706350699447300180979426989376884373532611824771220000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G036082P04AtanP5 : Rat := ((19152025069598210815426740175254049677976109996706783488565685926891530424946406165775208100625009765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G036082P04AtanP6 : Rat := ((8682756900933533136848575546712208574604479615007972528055051639931254483012187856351148964355630263052270763018750244140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G036082P04AtanH6_exact : hsum (-q11EdgeS000G036082P04AtanDown ^ 2) 6 0 = q11EdgeS000G036082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge8 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (-453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082P04AtanH5_exact : hsum (-q11EdgeS000G036082P04AtanDown ^ 2) 5 1 = q11EdgeS000G036082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge8 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (-453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-453359729291315520025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH6)) = q11EdgeS000G036082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P04AtanDown ^ 2) 5 0 q11EdgeS000G036082P04AtanH6 q11EdgeS000G036082P04AtanH5 q11EdgeS000G036082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_712e01d6336aa8b1 : q11EdgeS000G036082P04AtanH4 = N3.frac (301860524216055308251069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanH4_exact : hsum (-q11EdgeS000G036082P04AtanDown ^ 2) 4 2 = q11EdgeS000G036082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge8 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (-453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P04AtanH4 = N3.frac (301860524216055308251069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_712e01d6336aa8b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-453359729291315520025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-41214520844665047275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH5) = N3.frac (-41214520844665047275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-41214520844665047275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301860524216055308251069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH5)) = N3.frac (301860524216055308251069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301860524216055308251069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301860524216055308251069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH5)) = q11EdgeS000G036082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P04AtanDown ^ 2) 4 1 q11EdgeS000G036082P04AtanH5 q11EdgeS000G036082P04AtanH4 q11EdgeS000G036082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_130307994b56ec29 : q11EdgeS000G036082P04AtanH3 = N3.frac (821136711159836613496479570859265838683481958349) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanH3_exact : hsum (-q11EdgeS000G036082P04AtanDown ^ 2) 3 3 = q11EdgeS000G036082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge8 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (-453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P04AtanH3 = N3.frac (821136711159836613496479570859265838683481958349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_130307994b56ec29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P04AtanH4 = N3.frac (301860524216055308251069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_712e01d6336aa8b1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-453359729291315520025 : Int) * (301860524216055308251069 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-136851405542325427584735363377622838997156725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH4) = N3.frac (-136851405542325427584735363377622838997156725) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-136851405542325427584735363377622838997156725 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821136711159836613496479570859265838683481958349 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH4)) = N3.frac (821136711159836613496479570859265838683481958349) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821136711159836613496479570859265838683481958349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821136711159836613496479570859265838683481958349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH4)) = q11EdgeS000G036082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P04AtanDown ^ 2) 3 2 q11EdgeS000G036082P04AtanH4 q11EdgeS000G036082P04AtanH3 q11EdgeS000G036082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f9baea83dae73246 : q11EdgeS000G036082P04AtanH2 = N3.frac (1737378727805809151079547538570542639330398676180440970723480382770228967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanH2_exact : hsum (-q11EdgeS000G036082P04AtanDown ^ 2) 2 4 = q11EdgeS000G036082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge8 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (-453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P04AtanH2 = N3.frac (1737378727805809151079547538570542639330398676180440970723480382770228967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f9baea83dae73246
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P04AtanH3 = N3.frac (821136711159836613496479570859265838683481958349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_130307994b56ec29
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-453359729291315520025 : Int) * (821136711159836613496479570859265838683481958349 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-372270317082584670802187744653554937456156961299288235495144325438725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH3) = N3.frac (-372270317082584670802187744653554937456156961299288235495144325438725) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-372270317082584670802187744653554937456156961299288235495144325438725 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1737378727805809151079547538570542639330398676180440970723480382770228967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH3)) = N3.frac (1737378727805809151079547538570542639330398676180440970723480382770228967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1737378727805809151079547538570542639330398676180440970723480382770228967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1737378727805809151079547538570542639330398676180440970723480382770228967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH3)) = q11EdgeS000G036082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P04AtanDown ^ 2) 2 3 q11EdgeS000G036082P04AtanH3 q11EdgeS000G036082P04AtanH2 q11EdgeS000G036082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_396c47db6d3d6dfe : q11EdgeS000G036082P04AtanH1 = N3.frac (175060155030444248838680571144302751813065073217685553618372302743188531128056837070149123981181) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanH1_exact : hsum (-q11EdgeS000G036082P04AtanDown ^ 2) 1 5 = q11EdgeS000G036082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge8 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (-453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P04AtanH1 = N3.frac (175060155030444248838680571144302751813065073217685553618372302743188531128056837070149123981181) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_396c47db6d3d6dfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P04AtanH2 = N3.frac (1737378727805809151079547538570542639330398676180440970723480382770228967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f9baea83dae73246
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-453359729291315520025 : Int) * (1737378727805809151079547538570542639330398676180440970723480382770228967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-157531509942906357786053189918320087938032131883618916345954148477930752386333048921984712835 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH2) = N3.frac (-157531509942906357786053189918320087938032131883618916345954148477930752386333048921984712835) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-157531509942906357786053189918320087938032131883618916345954148477930752386333048921984712835 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (175060155030444248838680571144302751813065073217685553618372302743188531128056837070149123981181 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH2)) = N3.frac (175060155030444248838680571144302751813065073217685553618372302743188531128056837070149123981181) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (175060155030444248838680571144302751813065073217685553618372302743188531128056837070149123981181 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (175060155030444248838680571144302751813065073217685553618372302743188531128056837070149123981181 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH2)) = q11EdgeS000G036082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P04AtanDown ^ 2) 1 4 q11EdgeS000G036082P04AtanH2 q11EdgeS000G036082P04AtanH1 q11EdgeS000G036082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f89ff86a0441dfe3 : q11EdgeS000G036082P04AtanH0 = N3.frac (158789523759368242252407625909270293813707816732802884321178304002246726125840940572299415801499437055015499115588432587) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanH0_exact : hsum (-q11EdgeS000G036082P04AtanDown ^ 2) 0 6 = q11EdgeS000G036082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge8 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (-453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P04AtanH0 = N3.frac (158789523759368242252407625909270293813707816732802884321178304002246726125840940572299415801499437055015499115588432587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f89ff86a0441dfe3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P04AtanH1 = N3.frac (175060155030444248838680571144302751813065073217685553618372302743188531128056837070149123981181) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_396c47db6d3d6dfe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-453359729291315520025 : Int) * (175060155030444248838680571144302751813065073217685553618372302743188531128056837070149123981181 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-79365224494297931501463774508757048373692005713796643989215003672024056835812612922905738196542808716824941328649525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH1) = N3.frac (-79365224494297931501463774508757048373692005713796643989215003672024056835812612922905738196542808716824941328649525) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-79365224494297931501463774508757048373692005713796643989215003672024056835812612922905738196542808716824941328649525 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158789523759368242252407625909270293813707816732802884321178304002246726125840940572299415801499437055015499115588432587 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH1)) = N3.frac (158789523759368242252407625909270293813707816732802884321178304002246726125840940572299415801499437055015499115588432587) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158789523759368242252407625909270293813707816732802884321178304002246726125840940572299415801499437055015499115588432587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158789523759368242252407625909270293813707816732802884321178304002246726125840940572299415801499437055015499115588432587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P04AtanDown ^ 2)) * q11EdgeS000G036082P04AtanH1)) = q11EdgeS000G036082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P04AtanDown ^ 2) 0 5 q11EdgeS000G036082P04AtanH1 q11EdgeS000G036082P04AtanH0 q11EdgeS000G036082P04AtanH1_exact hBridge33
theorem q11EdgeS000G036082P04AtanP0_exact : (q11EdgeS000G036082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3d359459ccc7f7ca : q11EdgeS000G036082P04AtanP1 = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanP1_exact : (q11EdgeS000G036082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G036082P04AtanP1 = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d359459ccc7f7ca
  have hBridge2 : q11EdgeS000G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge10 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (453359729291315520025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P04AtanP0 * (q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (453359729291315520025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (453359729291315520025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P04AtanP0 * (q11EdgeS000G036082P04AtanDown ^ 2)) = q11EdgeS000G036082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04AtanDown ^ 2) 0 q11EdgeS000G036082P04AtanP0 q11EdgeS000G036082P04AtanP1 q11EdgeS000G036082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_619cc314a5879074 : q11EdgeS000G036082P04AtanP2 = N3.frac (205535044143094891508920878657436176000625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanP2_exact : (q11EdgeS000G036082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G036082P04AtanP2 = N3.frac (205535044143094891508920878657436176000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_619cc314a5879074
  have hBridge2 : q11EdgeS000G036082P04AtanP1 = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d359459ccc7f7ca
  have hBridge3 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge10 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (453359729291315520025 : Int) * (453359729291315520025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (205535044143094891508920878657436176000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P04AtanP1 * (q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (205535044143094891508920878657436176000625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205535044143094891508920878657436176000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (205535044143094891508920878657436176000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P04AtanP1 * (q11EdgeS000G036082P04AtanDown ^ 2)) = q11EdgeS000G036082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04AtanDown ^ 2) 1 q11EdgeS000G036082P04AtanP1 q11EdgeS000G036082P04AtanP2 q11EdgeS000G036082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9fa38b16c66c2284 : q11EdgeS000G036082P04AtanP3 = N3.frac (93181311972592085503675789463419391279110597275494496600015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanP3_exact : (q11EdgeS000G036082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G036082P04AtanP3 = N3.frac (93181311972592085503675789463419391279110597275494496600015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9fa38b16c66c2284
  have hBridge2 : q11EdgeS000G036082P04AtanP2 = N3.frac (205535044143094891508920878657436176000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_619cc314a5879074
  have hBridge3 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge10 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205535044143094891508920878657436176000625 : Int) * (453359729291315520025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (93181311972592085503675789463419391279110597275494496600015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P04AtanP2 * (q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (93181311972592085503675789463419391279110597275494496600015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93181311972592085503675789463419391279110597275494496600015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (93181311972592085503675789463419391279110597275494496600015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P04AtanP2 * (q11EdgeS000G036082P04AtanDown ^ 2)) = q11EdgeS000G036082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04AtanDown ^ 2) 2 q11EdgeS000G036082P04AtanP2 q11EdgeS000G036082P04AtanP3 q11EdgeS000G036082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_97300374bc02c2e2 : q11EdgeS000G036082P04AtanP4 = N3.frac (42244654370903965665398706350699447300180979426989376884373532611824771220000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanP4_exact : (q11EdgeS000G036082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G036082P04AtanP4 = N3.frac (42244654370903965665398706350699447300180979426989376884373532611824771220000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97300374bc02c2e2
  have hBridge2 : q11EdgeS000G036082P04AtanP3 = N3.frac (93181311972592085503675789463419391279110597275494496600015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9fa38b16c66c2284
  have hBridge3 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge10 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93181311972592085503675789463419391279110597275494496600015625 : Int) * (453359729291315520025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (42244654370903965665398706350699447300180979426989376884373532611824771220000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P04AtanP3 * (q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (42244654370903965665398706350699447300180979426989376884373532611824771220000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42244654370903965665398706350699447300180979426989376884373532611824771220000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (42244654370903965665398706350699447300180979426989376884373532611824771220000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P04AtanP3 * (q11EdgeS000G036082P04AtanDown ^ 2)) = q11EdgeS000G036082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04AtanDown ^ 2) 3 q11EdgeS000G036082P04AtanP3 q11EdgeS000G036082P04AtanP4 q11EdgeS000G036082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_17fe8907e0972f0b : q11EdgeS000G036082P04AtanP5 = N3.frac (19152025069598210815426740175254049677976109996706783488565685926891530424946406165775208100625009765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanP5_exact : (q11EdgeS000G036082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G036082P04AtanP5 = N3.frac (19152025069598210815426740175254049677976109996706783488565685926891530424946406165775208100625009765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17fe8907e0972f0b
  have hBridge2 : q11EdgeS000G036082P04AtanP4 = N3.frac (42244654370903965665398706350699447300180979426989376884373532611824771220000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97300374bc02c2e2
  have hBridge3 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge10 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42244654370903965665398706350699447300180979426989376884373532611824771220000390625 : Int) * (453359729291315520025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (19152025069598210815426740175254049677976109996706783488565685926891530424946406165775208100625009765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P04AtanP4 * (q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (19152025069598210815426740175254049677976109996706783488565685926891530424946406165775208100625009765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19152025069598210815426740175254049677976109996706783488565685926891530424946406165775208100625009765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (19152025069598210815426740175254049677976109996706783488565685926891530424946406165775208100625009765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P04AtanP4 * (q11EdgeS000G036082P04AtanDown ^ 2)) = q11EdgeS000G036082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04AtanDown ^ 2) 4 q11EdgeS000G036082P04AtanP4 q11EdgeS000G036082P04AtanP5 q11EdgeS000G036082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_76ffd728c6ba6319 : q11EdgeS000G036082P04AtanP6 = N3.frac (8682756900933533136848575546712208574604479615007972528055051639931254483012187856351148964355630263052270763018750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanP6_exact : (q11EdgeS000G036082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G036082P04AtanP6 = N3.frac (8682756900933533136848575546712208574604479615007972528055051639931254483012187856351148964355630263052270763018750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_76ffd728c6ba6319
  have hBridge2 : q11EdgeS000G036082P04AtanP5 = N3.frac (19152025069598210815426740175254049677976109996706783488565685926891530424946406165775208100625009765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17fe8907e0972f0b
  have hBridge3 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21292245755 : Int) * (21292245755 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453359729291315520025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P04AtanDown ^ 2) = (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanDown) := pow_two q11EdgeS000G036082P04AtanDown
  have hBridge10 : (q11EdgeS000G036082P04AtanDown ^ 2) = N3.frac (453359729291315520025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19152025069598210815426740175254049677976109996706783488565685926891530424946406165775208100625009765625 : Int) * (453359729291315520025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8682756900933533136848575546712208574604479615007972528055051639931254483012187856351148964355630263052270763018750244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P04AtanP5 * (q11EdgeS000G036082P04AtanDown ^ 2)) = N3.frac (8682756900933533136848575546712208574604479615007972528055051639931254483012187856351148964355630263052270763018750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8682756900933533136848575546712208574604479615007972528055051639931254483012187856351148964355630263052270763018750244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8682756900933533136848575546712208574604479615007972528055051639931254483012187856351148964355630263052270763018750244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P04AtanP5 * (q11EdgeS000G036082P04AtanDown ^ 2)) = q11EdgeS000G036082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P04AtanDown ^ 2) 5 q11EdgeS000G036082P04AtanP5 q11EdgeS000G036082P04AtanP6 q11EdgeS000G036082P04AtanP5_exact hBridge19
def q11EdgeS000G036082P04AtanSeries : QI := ⟨((13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Rat) / (819 * 2 ^ 507)), ((13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS000G036082P04AtanShifted : QI := ⟨((13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Rat) / (819 * 2 ^ 507)), ((13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS000G036082P04AtanPositive : QI := ⟨((50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611 : Rat) / (78105926513671875 * 2 ^ 507)), ((50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS000G036082P04AtanValue : QI := ⟨((1684545608359 : Rat) / 1099511627776), ((1684545608361 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8acff93259b189c6 : q11EdgeS000G036082P04AtanSeries.lo = N3.frac (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c97725750fa31f59 : q11EdgeS000G036082P04AtanSeries.hi = N3.frac (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanSeries_exact : atser q11EdgeS000G036082P04AtanRatio = q11EdgeS000G036082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082P04AtanRatio q11EdgeS000G036082P04AtanDown q11EdgeS000G036082P04AtanUp q11EdgeS000G036082P04AtanH0 q11EdgeS000G036082P04AtanP6 q11EdgeS000G036082P04AtanSeries
    q11EdgeS000G036082P04AtanDown_exact q11EdgeS000G036082P04AtanUp_exact q11EdgeS000G036082P04AtanH0_exact q11EdgeS000G036082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P04AtanDown = N3.frac (21292245755) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082P04AtanUp = N3.frac (42584491511) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P04AtanH0 = N3.frac (158789523759368242252407625909270293813707816732802884321178304002246726125840940572299415801499437055015499115588432587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f89ff86a0441dfe3
  have hBridge7 : q11EdgeS000G036082P04AtanP6 = N3.frac (8682756900933533136848575546712208574604479615007972528055051639931254483012187856351148964355630263052270763018750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_76ffd728c6ba6319
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21292245755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21292245755 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (21292245755 : Int) * (158789523759368242252407625909270293813707816732802884321178304002246726125840940572299415801499437055015499115588432587 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (3380985563203880097580637911296288428602523021639340182939364799989937364815584362705749506688456311269543462503094058077654418185 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanH0) = N3.frac (3380985563203880097580637911296288428602523021639340182939364799989937364815584362705749506688456311269543462503094058077654418185) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21292245755 : Int) * (8682756900933533136848575546712208574604479615007972528055051639931254483012187856351148964355630263052270763018750244140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (184875393765598976470215916762279827229296831886637537351636791686632041757740976497655301325673814778824245496996595871208436279296875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanP6) = N3.frac (184875393765598976470215916762279827229296831886637537351636791686632041757740976497655301325673814778824245496996595871208436279296875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (184875393765598976470215916762279827229296831886637537351636791686632041757740976497655301325673814778824245496996595871208436279296875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (184875393765598976470215916762279827229296831886637537351636791686632041757740976497655301325673814778824245496996595871208436279296875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanP6) / (13 : Rat)) = N3.frac (184875393765598976470215916762279827229296831886637537351636791686632041757740976497655301325673814778824245496996595871208436279296875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((3380985563203880097580637911296288428602523021639340182939364799989937364815584362705749506688456311269543462503094058077654418185 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (184875393765598976470215916762279827229296831886637537351636791686632041757740976497655301325673814778824245496996595871208436279296875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanH0) - ((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanP6) / (13 : Rat))) = N3.frac (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((3380985563203880097580637911296288428602523021639340182939364799989937364815584362705749506688456311269543462503094058077654418185 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (184875393765598976470215916762279827229296831886637537351636791686632041757740976497655301325673814778824245496996595871208436279296875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (13283922415079807988037799331885051604508558953881341837109048027494078529259967418112260970547566910791870614135278416994491590892187365566395636315887445 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanH0) + ((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanP6) / (13 : Rat))) = N3.frac (13283922415079807988037799331885051604508558953881341837109048027494078529259967418112260970547566910791870614135278416994491590892187365566395636315887445) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42584491511 : Int) * 549755813888 - (21292245755 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G036082P04AtanUp - q11EdgeS000G036082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((13283922415079807988037799331885051604508558953881341837109048027494078529259967418112260970547566910791870614135278416994491590892187365566395636315887445 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanH0) + ((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P04AtanUp - q11EdgeS000G036082P04AtanDown)) = N3.frac (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082P04AtanSeries.lo = N3.frac (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8acff93259b189c6
  have hBridge52 : q11EdgeS000G036082P04AtanSeries.hi = N3.frac (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c97725750fa31f59
  have hInt53 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanH0) - ((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanP6) / (13 : Rat))) = q11EdgeS000G036082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanH0) + ((q11EdgeS000G036082P04AtanDown * q11EdgeS000G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P04AtanUp - q11EdgeS000G036082P04AtanDown)) = q11EdgeS000G036082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5b247b82a64f49f9 : q11EdgeS000G036082P04AtanShifted.lo = N3.frac (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0f90846bbf05a7d : q11EdgeS000G036082P04AtanShifted.hi = N3.frac (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanShifted_exact : atanS q11EdgeS000G036082P04AtanReduced = q11EdgeS000G036082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082P04AtanReduced q11EdgeS000G036082P04AtanRatio q11EdgeS000G036082P04AtanIndex q11EdgeS000G036082P04AtanSeries q11EdgeS000G036082P04AtanShifted
    q11EdgeS000G036082P04AtanIndex_exact q11EdgeS000G036082P04AtanRatio_exact q11EdgeS000G036082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P04AtanSeries.lo = N3.frac (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8acff93259b189c6
  have hBridge5 : q11EdgeS000G036082P04AtanSeries.hi = N3.frac (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c97725750fa31f59
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082P04AtanSeries.lo) = N3.frac (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082P04AtanSeries.hi) = N3.frac (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082P04AtanShifted.lo = N3.frac (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b247b82a64f49f9
  have hBridge17 : q11EdgeS000G036082P04AtanShifted.hi = N3.frac (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0f90846bbf05a7d
  have hInt18 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082P04AtanSeries.lo) = q11EdgeS000G036082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082P04AtanSeries.hi) = q11EdgeS000G036082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_777928f336b81975 : q11EdgeS000G036082P04AtanPositive.lo = N3.frac (50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca9cac0d72505395 : q11EdgeS000G036082P04AtanPositive.hi = N3.frac (50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P04AtanPositive_exact : atanP q11EdgeS000G036082P04AtanMagnitude = q11EdgeS000G036082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082P04AtanMagnitude q11EdgeS000G036082P04AtanReduced q11EdgeS000G036082P04AtanShifted q11EdgeS000G036082P04AtanPositive
    q11EdgeS000G036082P04AtanReduced_exact q11EdgeS000G036082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P04AtanMagnitude = N3.frac (331138823786184436451) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (1 : Int) * 12825128970000000000 < (331138823786184436451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318313694816184436450 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082P04AtanShifted.lo = N3.frac (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b247b82a64f49f9
  have hBridge24 : q11EdgeS000G036082P04AtanShifted.hi = N3.frac (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0f90846bbf05a7d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (13283922415391906628505181855994124862711757587231940210991202736057756452835794988192020253125512552687500487716808965894446671965352879736480732222363477 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611 : Int) * 100000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P04AtanShifted.hi) = N3.frac (50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (13283922415079807964743499717419580569261353441834083606217647209777748822953731665596623709072203872087302647100377754862636658270616285794132665124481195 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077 : Int) * 200000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P04AtanShifted.lo) = N3.frac (50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082P04AtanPositive.lo = N3.frac (50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_777928f336b81975
  have hBridge46 : q11EdgeS000G036082P04AtanPositive.hi = N3.frac (50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca9cac0d72505395
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P04AtanShifted.hi) = q11EdgeS000G036082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P04AtanShifted.lo) = q11EdgeS000G036082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082P04AtanValue_exact : atanI q11EdgeS000G036082P04AtanArgument = q11EdgeS000G036082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082P04AtanArgument q11EdgeS000G036082P04AtanMagnitude q11EdgeS000G036082P04AtanPositive q11EdgeS000G036082P04AtanValue
    q11EdgeS000G036082P04AtanMagnitude_exact q11EdgeS000G036082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P04AtanArgument = N3.frac (331138823786184436451) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (0 : Int) * 12825128970000000000 ≤ (331138823786184436451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331138823786184436451 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P04AtanPositive.lo = N3.frac (50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_777928f336b81975
  have hBridge10 : q11EdgeS000G036082P04AtanPositive.hi = N3.frac (50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca9cac0d72505395
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1684545608359 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9488938575176043331067451003663214388559719724269242132803742733139402242914035869280268367922601678884979255883229089708452694014827461951176627569671431109205752283136 rfl
  have hInt13 : (50138892571853084921052438287887630735606327636953023186582817125594006195849417584139138133541371812829336357901880901893093505912022458398275180921376206256971701287611 : Int) * 1099511627776 < ((1684545608359 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23236975827496566428952109075704506627863984324916183435882971506005294769481331079564924571712597353177718428448700819429107524626287490571724545473528568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS000G036082P04AtanPositive.lo) = N3.frac (1684545608359) 1099511627776 := root129_rdn_cert (1684545608359 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1684545608361 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9488941197673011661545046039446247230931457833984752862731304714526246624232437328645065549218750801499179902285402601516034675779762251447750428609611564562749170122751 rfl
  have hInt17 : (50138892571882848969197490488167761695692818044599871004614073860550169647038232255283305655473666934526553602260895139682630819187077245153125509775839170278924586059077 : Int) * 1099511627776 ≤ (1684545608361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23236973204999598098474514039921473785492246215200672705955409524618450388162929620200127390416448230563517782046527307621525542861352701075150744433588435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS000G036082P04AtanPositive.hi) = N3.frac (1684545608361) 1099511627776 := root129_rup_cert (1684545608361 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082P04AtanValue.lo = N3.frac (1684545608359) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082P04AtanValue.hi = N3.frac (1684545608361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684545608359 : Int) * 1099511627776 = (1684545608359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082P04AtanPositive.lo) = q11EdgeS000G036082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684545608361 : Int) * 1099511627776 = (1684545608361 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082P04AtanPositive.hi) = q11EdgeS000G036082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082P04 : EV := ⟨⟨((-396980987393 : Rat) / 549755813888), ((-793961973517 : Rat) / 1099511627776)⟩, ⟨((554358320971 : Rat) / 1099511627776), ((1108716643475 : Rat) / 2199023255552)⟩, ⟨((1684545608359 : Rat) / 1099511627776), ((1684545608361 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082P04AtU_exact : edge q11EdgeS000G036082P04U q11EdgeS000G036082Y = q11EdgeS000G036082P04 := by
  refine q11Edge082_exact q11EdgeS000G036082P04U q11EdgeS000G036082Y q11EdgeS000G036082P04LogArgument q11EdgeS000G036082P04AtanArgument q11EdgeS000G036082P04LogValue q11EdgeS000G036082P04AtanValue q11EdgeS000G036082P04
    q11EdgeS000G036082P04LogArgument_exact q11EdgeS000G036082P04AtanArgument_exact q11EdgeS000G036082P04LogValue_exact q11EdgeS000G036082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P04U = N3.frac (331138823786184436451) (200156827609215245000) := rfl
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
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (331138823786184436451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331138823786184436451 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082P04LogValue.lo = N3.frac (554358320971) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G036082P04LogValue.hi = N3.frac (1108716643475) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554358320971 : Int) * (1099511627776 : Int) = (554358320971 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.lo) = N3.frac (554358320971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1108716643475 : Int) * (2199023255552 : Int) = (1108716643475 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.hi) = N3.frac (1108716643475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082P04AtanValue.lo = N3.frac (1684545608359) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082P04AtanValue.hi = N3.frac (1684545608361) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554358320971 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545153306805 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.lo) - (1 : Rat)) = N3.frac (-545153306805) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44014951867017694489580929024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (331138823786184436451 : Int) * (-545153306805 : Int) * (44014951867017694489580929024000 : Int) = (-36104284959711327160977605669811 : Int) * 200156827609215245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.lo) - (1 : Rat))) = N3.frac (-36104284959711327160977605669811) (44014951867017694489580929024000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1684545608359 : Int) * (343866811461075738199851008 : Int) = (33757054192267632906609375 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082P04AtanValue.lo) = N3.frac (33757054192267632906609375) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44014951867017694489580929024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44014951867017694489580929024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-36104284959711327160977605669811 : Int) * 343866811461075738199851008 + (33757054192267632906609375 : Int) * 44014951867017694489580929024000) * (44014951867017694489580929024000 : Int) = (-31783382023101070148931605669811 : Int) * 44014951867017694489580929024000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P04AtanValue.lo)) = N3.frac (-31783382023101070148931605669811) (44014951867017694489580929024000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1108716643475 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090306612077 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090306612077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (331138823786184436451 : Int) * (-1090306612077 : Int) * (440149518670176944895809290240000 : Int) = (-361042849089477454745555315618727 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.hi) - (1 : Rat))) = N3.frac (-361042849089477454745555315618727) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1684545608361 : Int) * (343866811461075738199851008 : Int) = (33757054192307711434640625 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082P04AtanValue.hi) = N3.frac (33757054192307711434640625) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-361042849089477454745555315618727 : Int) * 343866811461075738199851008 + (33757054192307711434640625 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (-317833819723323584109215315618727 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P04AtanValue.hi)) = N3.frac (-317833819723323584109215315618727) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44014951867017694489580929024000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-793961974786 : Int) * 44014951867017694489580929024000 ≤ (-31783382023101070148931605669811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1792702533152212152300196593664 rfl
  have hInt80 : (-31783382023101070148931605669811 : Int) * 1099511627776 < ((-793961974786 : Int)+1) * 44014951867017694489580929024000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42222249333865482337280732430335 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P04AtanValue.lo))) = N3.frac (-793961974786) 1099511627776 := root129_rdn_cert (-793961974786 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-793961973517 : Int)-1) * 440149518670176944895809290240000 < (-317833819723323584109215315618727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116226183046902328693135505358847 rfl
  have hInt84 : (-317833819723323584109215315618727 : Int) * 1099511627776 ≤ (-793961973517 : Int) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323923335623274616202673784881152 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P04AtanValue.hi))) = N3.frac (-793961973517) 1099511627776 := root129_rup_cert (-793961973517 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082P04.g.lo = N3.frac (-396980987393) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-793961974786 : Int) * 549755813888 = (-396980987393 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P04AtanValue.lo))) = q11EdgeS000G036082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082P04.g.hi = N3.frac (-793961973517) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-793961973517 : Int) * 1099511627776 = (-793961973517 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P04AtanValue.hi))) = q11EdgeS000G036082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082P04.l.lo = N3.frac (554358320971) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554358320971 : Int) * 1099511627776 = (554358320971 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.lo) = q11EdgeS000G036082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082P04.l.hi = N3.frac (1108716643475) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1108716643475 : Int) * 2199023255552 = (1108716643475 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P04LogValue.hi) = q11EdgeS000G036082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082P04.a.lo = N3.frac (1684545608359) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1684545608359 : Int) * 1099511627776 = (1684545608359 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082P04AtanValue.lo = q11EdgeS000G036082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082P04.a.hi = N3.frac (1684545608361) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1684545608361 : Int) * 1099511627776 = (1684545608361 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082P04AtanValue.hi = q11EdgeS000G036082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082P04_exact : edge (q11EdgeS000G036082X - pinnedEdge 4) q11EdgeS000G036082Y = q11EdgeS000G036082P04 := by
  rw [q11EdgeS000G036082P04U_exact]
  exact q11EdgeS000G036082P04AtU_exact

end Li2Lean.P0.Q11Data
end
