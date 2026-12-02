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
def q11EdgeS000G036082P06U : Rat := ((281099616883880625201 : Rat) / 200156827609215245000)
def q11EdgeS000G036082P06LogArgument : Rat := ((79181478545361598709827005237710636290401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082P06AtanArgument : Rat := ((93699872294626875067 : Rat) / 4275042990000000000)
theorem q11EdgeS000G036082P06U_exact : q11EdgeS000G036082X - pinnedEdge 6 = q11EdgeS000G036082P06U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 32 - (32 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (281099616883880625201 : Int) * 200156827609215245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G036082X - pinnedEdge 6) = N3.frac (281099616883880625201) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082P06U = N3.frac (281099616883880625201) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (281099616883880625201 : Int) * 200156827609215245000 = (281099616883880625201 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X - pinnedEdge 6) = q11EdgeS000G036082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082P06LogArgument_exact : q11EdgeS000G036082P06U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082P06LogArgument := by
  have hBridge1 : q11EdgeS000G036082P06U = N3.frac (281099616883880625201) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281099616883880625201 : Int) * (281099616883880625201 : Int) * (40062755638585110169598444740410025000000 : Int) = (79016994612264465448927005237710636290401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082P06U * q11EdgeS000G036082P06U) = N3.frac (79016994612264465448927005237710636290401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06U ^ 2) = (q11EdgeS000G036082P06U * q11EdgeS000G036082P06U) := pow_two q11EdgeS000G036082P06U
  have hBridge8 : (q11EdgeS000G036082P06U ^ 2) = N3.frac (79016994612264465448927005237710636290401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((79016994612264465448927005237710636290401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (79181478545361598709827005237710636290401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082P06U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (79181478545361598709827005237710636290401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082P06LogArgument = N3.frac (79181478545361598709827005237710636290401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79181478545361598709827005237710636290401 : Int) * 40062755638585110169598444740410025000000 = (79181478545361598709827005237710636290401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082P06U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082P06AtanArgument_exact : q11EdgeS000G036082P06U / q11EdgeS000G036082Y = q11EdgeS000G036082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G036082P06U = N3.frac (281099616883880625201) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (281099616883880625201 : Int) * 40031365521843049 * (4275042990000000000 : Int) = (93699872294626875067 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082P06U / q11EdgeS000G036082Y) = N3.frac (93699872294626875067) (4275042990000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082P06AtanArgument = N3.frac (93699872294626875067) (4275042990000000000) := rfl
  have hInt10 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93699872294626875067 : Int) * 4275042990000000000 = (93699872294626875067 : Int) * 4275042990000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082P06U / q11EdgeS000G036082Y) = q11EdgeS000G036082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082P06LogK : Int := 1
def q11EdgeS000G036082P06LogDown : Rat := ((67909829043 : Rat) / 68719476736)
def q11EdgeS000G036082P06LogUp : Rat := ((1086557264689 : Rat) / 1099511627776)
def q11EdgeS000G036082P06LogY : Rat := ((-809647693 : Rat) / 136629305779)
theorem q11EdgeS000G036082P06LogK_exact : logRed q11EdgeS000G036082P06LogArgument = q11EdgeS000G036082P06LogK := by
  have hBridge1 : q11EdgeS000G036082P06LogArgument = N3.frac (79181478545361598709827005237710636290401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11915310335991739034268939958093706869601 : Int) * 79181478545361598709827005237710636290401 + (-23549850096232063129557802823884488695795 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082P06LogArgument.num = (79181478545361598709827005237710636290401 : Int) ∧ q11EdgeS000G036082P06LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (11915310335991739034268939958093706869601) (-23549850096232063129557802823884488695795) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79181478545361598709827005237710636290401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79181478545361598709827005237710636290401 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79181478545361598709827005237710636290401 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80125511277170220339196889480820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79181478545361598709827005237710636290401 : Int) * 1 * (80125511277170220339196889480820050000000 : Int) = (79181478545361598709827005237710636290401 : Int) * 40062755638585110169598444740410025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082P06LogArgument / pow2z (1 : Int)) = N3.frac (79181478545361598709827005237710636290401) (80125511277170220339196889480820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80125511277170220339196889480820050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80125511277170220339196889480820049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (79181478545361598709827005237710636290401 : Int) * 3 ≤ (4 : Int) * 80125511277170220339196889480820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82957609472596085227306542210148291128797 rfl
  have hBridge42 : (q11EdgeS000G036082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80125511277170220339196889480820050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80125511277170220339196889480820049999999 rfl
  have hInt45 : (2 : Int) * 80125511277170220339196889480820050000000 ≤ (79181478545361598709827005237710636290401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77293413081744355451087236751491808871203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G036082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79181478545361598709827005237710636290401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G036082P06LogDown_exact : rdn (q11EdgeS000G036082P06LogArgument / pow2z q11EdgeS000G036082P06LogK) = q11EdgeS000G036082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P06LogArgument = N3.frac (79181478545361598709827005237710636290401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80125511277170220339196889480820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79181478545361598709827005237710636290401 : Int) * 1 * (80125511277170220339196889480820050000000 : Int) = (79181478545361598709827005237710636290401 : Int) * 40062755638585110169598444740410025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P06LogArgument / pow2z q11EdgeS000G036082P06LogK) = N3.frac (79181478545361598709827005237710636290401) (80125511277170220339196889480820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80125511277170220339196889480820050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086557264688 : Int) * 80125511277170220339196889480820050000000 ≤ (79181478545361598709827005237710636290401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71380019235556231320825560180107353778176 rfl
  have hInt18 : (79181478545361598709827005237710636290401 : Int) * 1099511627776 < ((1086557264688 : Int)+1) * 80125511277170220339196889480820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8745492041613989018371329300712696221823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082P06LogArgument / pow2z q11EdgeS000G036082P06LogK)) = N3.frac (1086557264688) 1099511627776 := root129_rdn_cert (1086557264688 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P06LogDown = N3.frac (67909829043) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086557264688 : Int) * 68719476736 = (67909829043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082P06LogArgument / pow2z q11EdgeS000G036082P06LogK)) = q11EdgeS000G036082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P06LogUp_exact : rup (q11EdgeS000G036082P06LogArgument / pow2z q11EdgeS000G036082P06LogK) = q11EdgeS000G036082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P06LogArgument = N3.frac (79181478545361598709827005237710636290401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80125511277170220339196889480820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79181478545361598709827005237710636290401 : Int) * 1 * (80125511277170220339196889480820050000000 : Int) = (79181478545361598709827005237710636290401 : Int) * 40062755638585110169598444740410025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P06LogArgument / pow2z q11EdgeS000G036082P06LogK) = N3.frac (79181478545361598709827005237710636290401) (80125511277170220339196889480820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80125511277170220339196889480820050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086557264689 : Int)-1) * 80125511277170220339196889480820050000000 < (79181478545361598709827005237710636290401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71380019235556231320825560180107353778175 rfl
  have hInt18 : (79181478545361598709827005237710636290401 : Int) * 1099511627776 ≤ (1086557264689 : Int) * 80125511277170220339196889480820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8745492041613989018371329300712696221824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082P06LogArgument / pow2z q11EdgeS000G036082P06LogK)) = N3.frac (1086557264689) 1099511627776 := root129_rup_cert (1086557264689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P06LogUp = N3.frac (1086557264689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086557264689 : Int) * 1099511627776 = (1086557264689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082P06LogArgument / pow2z q11EdgeS000G036082P06LogK)) = q11EdgeS000G036082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P06LogY_exact : logCoordinate q11EdgeS000G036082P06LogDown = q11EdgeS000G036082P06LogY := by
  have hBridge1 : q11EdgeS000G036082P06LogDown = N3.frac (67909829043) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((67909829043 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-809647693 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082P06LogDown - (1 : Rat)) = N3.frac (-809647693) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((67909829043 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (136629305779 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082P06LogDown + (1 : Rat)) = N3.frac (136629305779) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-809647693 : Int) * 68719476736 * (136629305779 : Int) = (-809647693 : Int) * 68719476736 * (136629305779 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082P06LogDown - (1 : Rat)) / (q11EdgeS000G036082P06LogDown + (1 : Rat))) = N3.frac (-809647693) (136629305779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082P06LogDown = ((q11EdgeS000G036082P06LogDown - (1 : Rat)) / (q11EdgeS000G036082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082P06LogDown = N3.frac (-809647693) (136629305779) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt23 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-809647693 : Int) * 136629305779 = (-809647693 : Int) * 136629305779 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082P06LogDown = q11EdgeS000G036082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082P06LogH0 : Rat := ((7855013562760819153715281711349719306192931215255259703346489205628355886938991566649193379060569590305470557296588 : Rat) / 7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465)
def q11EdgeS000G036082P06LogH1 : Rat := ((140262646212096898312265057687083134171222982716259031484596944529154343414131744459352450627 : Rat) / 420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865)
def q11EdgeS000G036082P06LogH2 : Rat := ((4508242803565894088922651188899692414020527195409460559890132117087328 : Rat) / 22540648619296592771235328181817170728802814212425283042274742824827265)
def q11EdgeS000G036082P06LogH3 : Rat := ((34500270729570399910914472763743595785183169375 : Rat) / 241495299099631708767309479294366103773948441733)
def q11EdgeS000G036082P06LogH4 : Rat := ((205349138938647332765492 : Rat) / 1848089152567496796887259)
def q11EdgeS000G036082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P06LogP1 : Rat := ((655529386780222249 : Rat) / 18667567197651482796841)
def q11EdgeS000G036082P06LogP2 : Rat := ((429718776932454220269764985834618001 : Rat) / 348478065078833634584862163483933771679579281)
def q11EdgeS000G036082P06LogP3 : Rat := ((281693286330478829062316548356883259689416184796104249 : Rat) / 6505237696766693440471956185228620700953193134899071585072075851321)
def q11EdgeS000G036082P06LogP4 : Rat := ((184658227248324349290186471939914170606806253823180090737577177593236001 : Rat) / 121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961)
def q11EdgeS000G036082P06LogP5 : Rat := ((121048894472016987579086179060929007916914178047481467513814673082603487801492385887986249 : Rat) / 2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201)
def q11EdgeS000G036082P06LogP6 : Rat := ((79351107563665130733208751016056533141098628736433790381902298533078714441679449632551145457313607275854001 : Rat) / 42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041)
theorem q11EdgeS000G036082P06LogH6_exact : hsum (q11EdgeS000G036082P06LogY ^ 2) 6 0 = q11EdgeS000G036082P06LogH6 := by
  have hBridge1 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt2 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge6 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge8 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082P06LogH5_exact : hsum (q11EdgeS000G036082P06LogY ^ 2) 5 1 = q11EdgeS000G036082P06LogH5 := by
  have hBridge1 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt2 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge6 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge8 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (655529386780222249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18667567197651482796841 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH6)) = q11EdgeS000G036082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 5 0 q11EdgeS000G036082P06LogH6 q11EdgeS000G036082P06LogH5 q11EdgeS000G036082P06LogH6_exact hBridge32
theorem q11EdgeS000G036082P06LogH4_exact : hsum (q11EdgeS000G036082P06LogY ^ 2) 4 2 = q11EdgeS000G036082P06LogH4 := by
  have hBridge1 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt2 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge6 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge8 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P06LogH4 = N3.frac (205349138938647332765492) (1848089152567496796887259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205343239174166310765251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (655529386780222249 : Int) * (1 : Int) * (205343239174166310765251 : Int) = (655529386780222249 : Int) * 18667567197651482796841 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH5) = N3.frac (655529386780222249) (205343239174166310765251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205343239174166310765251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1848089152567496796887259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205343239174166310765251 + (655529386780222249 : Int) * 9) * (1848089152567496796887259 : Int) = (205349138938647332765492 : Int) * 9 * 205343239174166310765251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH5)) = N3.frac (205349138938647332765492) (1848089152567496796887259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1848089152567496796887259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1848089152567496796887259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205349138938647332765492 : Int) * 1848089152567496796887259 = (205349138938647332765492 : Int) * 1848089152567496796887259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH5)) = q11EdgeS000G036082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 4 1 q11EdgeS000G036082P06LogH5 q11EdgeS000G036082P06LogH4 q11EdgeS000G036082P06LogH5_exact hBridge32
theorem q11EdgeS000G036082P06LogH3_exact : hsum (q11EdgeS000G036082P06LogY ^ 2) 3 3 = q11EdgeS000G036082P06LogH3 := by
  have hBridge1 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt2 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge6 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge8 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P06LogH3 = N3.frac (34500270729570399910914472763743595785183169375) (241495299099631708767309479294366103773948441733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P06LogH4 = N3.frac (205349138938647332765492) (1848089152567496796887259) := rfl
  have hInt19 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1848089152567496796887259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34499328442804529823901354184909443396278348819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (655529386780222249 : Int) * (205349138938647332765492 : Int) * (34499328442804529823901354184909443396278348819 : Int) = (134612395124298144731225547736055557831508 : Int) * 18667567197651482796841 * 1848089152567496796887259 := rfl
  have hBridge23 : ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH4) = N3.frac (134612395124298144731225547736055557831508) (34499328442804529823901354184909443396278348819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34499328442804529823901354184909443396278348819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241495299099631708767309479294366103773948441733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34499328442804529823901354184909443396278348819 + (134612395124298144731225547736055557831508 : Int) * 7) * (241495299099631708767309479294366103773948441733 : Int) = (34500270729570399910914472763743595785183169375 : Int) * 7 * 34499328442804529823901354184909443396278348819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH4)) = N3.frac (34500270729570399910914472763743595785183169375) (241495299099631708767309479294366103773948441733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241495299099631708767309479294366103773948441733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241495299099631708767309479294366103773948441733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34500270729570399910914472763743595785183169375 : Int) * 241495299099631708767309479294366103773948441733 = (34500270729570399910914472763743595785183169375 : Int) * 241495299099631708767309479294366103773948441733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH4)) = q11EdgeS000G036082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 3 2 q11EdgeS000G036082P06LogH4 q11EdgeS000G036082P06LogH3 q11EdgeS000G036082P06LogH4_exact hBridge32
theorem q11EdgeS000G036082P06LogH2_exact : hsum (q11EdgeS000G036082P06LogY ^ 2) 2 4 = q11EdgeS000G036082P06LogH2 := by
  have hBridge1 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt2 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge6 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge8 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P06LogH2 = N3.frac (4508242803565894088922651188899692414020527195409460559890132117087328) (22540648619296592771235328181817170728802814212425283042274742824827265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P06LogH3 = N3.frac (34500270729570399910914472763743595785183169375) (241495299099631708767309479294366103773948441733) := rfl
  have hInt19 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241495299099631708767309479294366103773948441733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4508129723859318554247065636363434145760562842485056608454948564965453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (655529386780222249 : Int) * (34500270729570399910914472763743595785183169375 : Int) * (4508129723859318554247065636363434145760562842485056608454948564965453 : Int) = (22615941315106935117110507251653651992870584880790287036710424375 : Int) * 18667567197651482796841 * 241495299099631708767309479294366103773948441733 := rfl
  have hBridge23 : ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH3) = N3.frac (22615941315106935117110507251653651992870584880790287036710424375) (4508129723859318554247065636363434145760562842485056608454948564965453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4508129723859318554247065636363434145760562842485056608454948564965453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22540648619296592771235328181817170728802814212425283042274742824827265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4508129723859318554247065636363434145760562842485056608454948564965453 + (22615941315106935117110507251653651992870584880790287036710424375 : Int) * 5) * (22540648619296592771235328181817170728802814212425283042274742824827265 : Int) = (4508242803565894088922651188899692414020527195409460559890132117087328 : Int) * 5 * 4508129723859318554247065636363434145760562842485056608454948564965453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH3)) = N3.frac (4508242803565894088922651188899692414020527195409460559890132117087328) (22540648619296592771235328181817170728802814212425283042274742824827265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22540648619296592771235328181817170728802814212425283042274742824827265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22540648619296592771235328181817170728802814212425283042274742824827265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4508242803565894088922651188899692414020527195409460559890132117087328 : Int) * 22540648619296592771235328181817170728802814212425283042274742824827265 = (4508242803565894088922651188899692414020527195409460559890132117087328 : Int) * 22540648619296592771235328181817170728802814212425283042274742824827265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH3)) = q11EdgeS000G036082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 2 3 q11EdgeS000G036082P06LogH3 q11EdgeS000G036082P06LogH2 q11EdgeS000G036082P06LogH3_exact hBridge32
theorem q11EdgeS000G036082P06LogH1_exact : hsum (q11EdgeS000G036082P06LogY ^ 2) 1 5 = q11EdgeS000G036082P06LogH1 := by
  have hBridge1 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt2 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge6 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge8 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P06LogH1 = N3.frac (140262646212096898312265057687083134171222982716259031484596944529154343414131744459352450627) (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P06LogH2 = N3.frac (4508242803565894088922651188899692414020527195409460559890132117087328) (22540648619296592771235328181817170728802814212425283042274742824827265) := rfl
  have hInt19 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22540648619296592771235328181817170728802814212425283042274742824827265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (655529386780222249 : Int) * (4508242803565894088922651188899692414020527195409460559890132117087328 : Int) * (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 : Int) = (2955285640477900501888742041106622281397575834478400559984026328087414305521614381560672 : Int) * 18667567197651482796841 * 22540648619296592771235328181817170728802814212425283042274742824827265 := rfl
  have hBridge23 : ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH2) = N3.frac (2955285640477900501888742041106622281397575834478400559984026328087414305521614381560672) (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 + (2955285640477900501888742041106622281397575834478400559984026328087414305521614381560672 : Int) * 3) * (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 : Int) = (140262646212096898312265057687083134171222982716259031484596944529154343414131744459352450627 : Int) * 3 * 420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH2)) = N3.frac (140262646212096898312265057687083134171222982716259031484596944529154343414131744459352450627) (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140262646212096898312265057687083134171222982716259031484596944529154343414131744459352450627 : Int) * 420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 = (140262646212096898312265057687083134171222982716259031484596944529154343414131744459352450627 : Int) * 420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH2)) = q11EdgeS000G036082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 1 4 q11EdgeS000G036082P06LogH2 q11EdgeS000G036082P06LogH1 q11EdgeS000G036082P06LogH2_exact hBridge32
theorem q11EdgeS000G036082P06LogH0_exact : hsum (q11EdgeS000G036082P06LogY ^ 2) 0 6 = q11EdgeS000G036082P06LogH0 := by
  have hBridge1 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt2 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge6 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge8 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P06LogH0 = N3.frac (7855013562760819153715281711349719306192931215255259703346489205628355886938991566649193379060569590305470557296588) (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P06LogH1 = N3.frac (140262646212096898312265057687083134171222982716259031484596944529154343414131744459352450627) (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865) := rfl
  have hInt19 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (655529386780222249 : Int) * (140262646212096898312265057687083134171222982716259031484596944529154343414131744459352450627 : Int) * (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 : Int) = (91946286459587142801437122541987934666948161922118241781420253916146642756563974055240421961481883133859400123 : Int) * 18667567197651482796841 * 420779072779369261235289506835126082646824755421273659252110881508478767999478668534912669865 := rfl
  have hBridge23 : ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH1) = N3.frac (91946286459587142801437122541987934666948161922118241781420253916146642756563974055240421961481883133859400123) (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 + (91946286459587142801437122541987934666948161922118241781420253916146642756563974055240421961481883133859400123 : Int) * 1) * (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 : Int) = (7855013562760819153715281711349719306192931215255259703346489205628355886938991566649193379060569590305470557296588 : Int) * 1 * 7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH1)) = N3.frac (7855013562760819153715281711349719306192931215255259703346489205628355886938991566649193379060569590305470557296588) (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7855013562760819153715281711349719306192931215255259703346489205628355886938991566649193379060569590305470557296588 : Int) * 7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 = (7855013562760819153715281711349719306192931215255259703346489205628355886938991566649193379060569590305470557296588 : Int) * 7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P06LogY ^ 2) * q11EdgeS000G036082P06LogH1)) = q11EdgeS000G036082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 0 5 q11EdgeS000G036082P06LogH1 q11EdgeS000G036082P06LogH0 q11EdgeS000G036082P06LogH1_exact hBridge32
theorem q11EdgeS000G036082P06LogP0_exact : (q11EdgeS000G036082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P06LogP0 := by
  have hBridge1 : q11EdgeS000G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082P06LogP1_exact : (q11EdgeS000G036082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P06LogP1 := by
  have hBridge1 : q11EdgeS000G036082P06LogP1 = N3.frac (655529386780222249) (18667567197651482796841) := rfl
  have hBridge2 : q11EdgeS000G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt4 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge8 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge10 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (655529386780222249 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 1 * 18667567197651482796841 := rfl
  have hBridge15 : (q11EdgeS000G036082P06LogP0 * (q11EdgeS000G036082P06LogY ^ 2)) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (655529386780222249 : Int) * 18667567197651482796841 = (655529386780222249 : Int) * 18667567197651482796841 := rfl
  have hBridge19 : (q11EdgeS000G036082P06LogP0 * (q11EdgeS000G036082P06LogY ^ 2)) = q11EdgeS000G036082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 0 q11EdgeS000G036082P06LogP0 q11EdgeS000G036082P06LogP1 q11EdgeS000G036082P06LogP0_exact hBridge19
theorem q11EdgeS000G036082P06LogP2_exact : (q11EdgeS000G036082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P06LogP2 := by
  have hBridge1 : q11EdgeS000G036082P06LogP2 = N3.frac (429718776932454220269764985834618001) (348478065078833634584862163483933771679579281) := rfl
  have hBridge2 : q11EdgeS000G036082P06LogP1 = N3.frac (655529386780222249) (18667567197651482796841) := rfl
  have hBridge3 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt4 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge8 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge10 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge9.trans hBridge8
  have hInt11 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (348478065078833634584862163483933771679579281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (655529386780222249 : Int) * (655529386780222249 : Int) * (348478065078833634584862163483933771679579281 : Int) = (429718776932454220269764985834618001 : Int) * 18667567197651482796841 * 18667567197651482796841 := rfl
  have hBridge15 : (q11EdgeS000G036082P06LogP1 * (q11EdgeS000G036082P06LogY ^ 2)) = N3.frac (429718776932454220269764985834618001) (348478065078833634584862163483933771679579281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (348478065078833634584862163483933771679579281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (348478065078833634584862163483933771679579281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (429718776932454220269764985834618001 : Int) * 348478065078833634584862163483933771679579281 = (429718776932454220269764985834618001 : Int) * 348478065078833634584862163483933771679579281 := rfl
  have hBridge19 : (q11EdgeS000G036082P06LogP1 * (q11EdgeS000G036082P06LogY ^ 2)) = q11EdgeS000G036082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 1 q11EdgeS000G036082P06LogP1 q11EdgeS000G036082P06LogP2 q11EdgeS000G036082P06LogP1_exact hBridge19
theorem q11EdgeS000G036082P06LogP3_exact : (q11EdgeS000G036082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P06LogP3 := by
  have hBridge1 : q11EdgeS000G036082P06LogP3 = N3.frac (281693286330478829062316548356883259689416184796104249) (6505237696766693440471956185228620700953193134899071585072075851321) := rfl
  have hBridge2 : q11EdgeS000G036082P06LogP2 = N3.frac (429718776932454220269764985834618001) (348478065078833634584862163483933771679579281) := rfl
  have hBridge3 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt4 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge8 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge10 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge9.trans hBridge8
  have hInt11 : (348478065078833634584862163483933771679579281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6505237696766693440471956185228620700953193134899071585072075851321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (429718776932454220269764985834618001 : Int) * (655529386780222249 : Int) * (6505237696766693440471956185228620700953193134899071585072075851321 : Int) = (281693286330478829062316548356883259689416184796104249 : Int) * 348478065078833634584862163483933771679579281 * 18667567197651482796841 := rfl
  have hBridge15 : (q11EdgeS000G036082P06LogP2 * (q11EdgeS000G036082P06LogY ^ 2)) = N3.frac (281693286330478829062316548356883259689416184796104249) (6505237696766693440471956185228620700953193134899071585072075851321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6505237696766693440471956185228620700953193134899071585072075851321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6505237696766693440471956185228620700953193134899071585072075851321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (281693286330478829062316548356883259689416184796104249 : Int) * 6505237696766693440471956185228620700953193134899071585072075851321 = (281693286330478829062316548356883259689416184796104249 : Int) * 6505237696766693440471956185228620700953193134899071585072075851321 := rfl
  have hBridge19 : (q11EdgeS000G036082P06LogP2 * (q11EdgeS000G036082P06LogY ^ 2)) = q11EdgeS000G036082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 2 q11EdgeS000G036082P06LogP2 q11EdgeS000G036082P06LogP3 q11EdgeS000G036082P06LogP2_exact hBridge19
theorem q11EdgeS000G036082P06LogP4_exact : (q11EdgeS000G036082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P06LogP4 := by
  have hBridge1 : q11EdgeS000G036082P06LogP4 = N3.frac (184658227248324349290186471939914170606806253823180090737577177593236001) (121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961) := rfl
  have hBridge2 : q11EdgeS000G036082P06LogP3 = N3.frac (281693286330478829062316548356883259689416184796104249) (6505237696766693440471956185228620700953193134899071585072075851321) := rfl
  have hBridge3 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt4 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge8 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge10 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge9.trans hBridge8
  have hInt11 : (6505237696766693440471956185228620700953193134899071585072075851321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (281693286330478829062316548356883259689416184796104249 : Int) * (655529386780222249 : Int) * (121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961 : Int) = (184658227248324349290186471939914170606806253823180090737577177593236001 : Int) * 6505237696766693440471956185228620700953193134899071585072075851321 * 18667567197651482796841 := rfl
  have hBridge15 : (q11EdgeS000G036082P06LogP3 * (q11EdgeS000G036082P06LogY ^ 2)) = N3.frac (184658227248324349290186471939914170606806253823180090737577177593236001) (121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184658227248324349290186471939914170606806253823180090737577177593236001 : Int) * 121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961 = (184658227248324349290186471939914170606806253823180090737577177593236001 : Int) * 121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961 := rfl
  have hBridge19 : (q11EdgeS000G036082P06LogP3 * (q11EdgeS000G036082P06LogY ^ 2)) = q11EdgeS000G036082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 3 q11EdgeS000G036082P06LogP3 q11EdgeS000G036082P06LogP4 q11EdgeS000G036082P06LogP3_exact hBridge19
theorem q11EdgeS000G036082P06LogP5_exact : (q11EdgeS000G036082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P06LogP5 := by
  have hBridge1 : q11EdgeS000G036082P06LogP5 = N3.frac (121048894472016987579086179060929007916914178047481467513814673082603487801492385887986249) (2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201) := rfl
  have hBridge2 : q11EdgeS000G036082P06LogP4 = N3.frac (184658227248324349290186471939914170606806253823180090737577177593236001) (121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961) := rfl
  have hBridge3 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt4 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge8 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge10 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge9.trans hBridge8
  have hInt11 : (121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184658227248324349290186471939914170606806253823180090737577177593236001 : Int) * (655529386780222249 : Int) * (2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201 : Int) = (121048894472016987579086179060929007916914178047481467513814673082603487801492385887986249 : Int) * 121436961841087809880314431987049374501248125662705240765399965803312775757425301164476961 * 18667567197651482796841 := rfl
  have hBridge15 : (q11EdgeS000G036082P06LogP4 * (q11EdgeS000G036082P06LogY ^ 2)) = N3.frac (121048894472016987579086179060929007916914178047481467513814673082603487801492385887986249) (2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121048894472016987579086179060929007916914178047481467513814673082603487801492385887986249 : Int) * 2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201 = (121048894472016987579086179060929007916914178047481467513814673082603487801492385887986249 : Int) * 2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201 := rfl
  have hBridge19 : (q11EdgeS000G036082P06LogP4 * (q11EdgeS000G036082P06LogY ^ 2)) = q11EdgeS000G036082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 4 q11EdgeS000G036082P06LogP4 q11EdgeS000G036082P06LogP5 q11EdgeS000G036082P06LogP4_exact hBridge19
theorem q11EdgeS000G036082P06LogP6_exact : (q11EdgeS000G036082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P06LogP6 := by
  have hBridge1 : q11EdgeS000G036082P06LogP6 = N3.frac (79351107563665130733208751016056533141098628736433790381902298533078714441679449632551145457313607275854001) (42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041) := rfl
  have hBridge2 : q11EdgeS000G036082P06LogP5 = N3.frac (121048894472016987579086179060929007916914178047481467513814673082603487801492385887986249) (2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201) := rfl
  have hBridge3 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hInt4 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge8 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge10 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge9.trans hBridge8
  have hInt11 : (2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121048894472016987579086179060929007916914178047481467513814673082603487801492385887986249 : Int) * (655529386780222249 : Int) * (42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041 : Int) = (79351107563665130733208751016056533141098628736433790381902298533078714441679449632551145457313607275854001 : Int) * 2266932645447145618058435865577828951878286945770082997144215811074874383923877345649390516201618501709188080201 * 18667567197651482796841 := rfl
  have hBridge15 : (q11EdgeS000G036082P06LogP5 * (q11EdgeS000G036082P06LogY ^ 2)) = N3.frac (79351107563665130733208751016056533141098628736433790381902298533078714441679449632551145457313607275854001) (42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79351107563665130733208751016056533141098628736433790381902298533078714441679449632551145457313607275854001 : Int) * 42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041 = (79351107563665130733208751016056533141098628736433790381902298533078714441679449632551145457313607275854001 : Int) * 42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041 := rfl
  have hBridge19 : (q11EdgeS000G036082P06LogP5 * (q11EdgeS000G036082P06LogY ^ 2)) = q11EdgeS000G036082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06LogY ^ 2) 5 q11EdgeS000G036082P06LogP5 q11EdgeS000G036082P06LogP6 q11EdgeS000G036082P06LogP5_exact hBridge19
def q11EdgeS000G036082P06LogPositive : QI := ⟨((749092103271 : Rat) / 1099511627776), ((749092103273 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082P06LogPositive_exact : logPos q11EdgeS000G036082P06LogArgument q11EdgeS000G036082P06LogK = q11EdgeS000G036082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082P06LogArgument q11EdgeS000G036082P06LogK q11EdgeS000G036082P06LogDown q11EdgeS000G036082P06LogUp q11EdgeS000G036082P06LogY q11EdgeS000G036082P06LogH0 q11EdgeS000G036082P06LogP6 q11EdgeS000G036082P06LogPositive
    q11EdgeS000G036082P06LogDown_exact q11EdgeS000G036082P06LogUp_exact q11EdgeS000G036082P06LogY_exact q11EdgeS000G036082P06LogH0_exact q11EdgeS000G036082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P06LogDown = N3.frac (67909829043) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G036082P06LogUp = N3.frac (1086557264689) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P06LogY = N3.frac (-809647693) (136629305779) := rfl
  have hBridge7 : q11EdgeS000G036082P06LogH0 = N3.frac (7855013562760819153715281711349719306192931215255259703346489205628355886938991566649193379060569590305470557296588) (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465) := rfl
  have hBridge8 : q11EdgeS000G036082P06LogP6 = N3.frac (79351107563665130733208751016056533141098628736433790381902298533078714441679449632551145457313607275854001) (42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (67909829043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67909829042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (136629305779 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136629305778 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-809647693 : Int) * 1 < (0 : Int) * 136629305779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809647692 rfl
  have hBridge16 : q11EdgeS000G036082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082P06LogY) = N3.frac (809647693) (136629305779) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-809647693) (136629305779))
  have hInt18 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-809647693 : Int) * (7855013562760819153715281711349719306192931215255259703346489205628355886938991566649193379060569590305470557296588 : Int) * (1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 : Int) = (-6359793609573007938595790216439392152456667371339107424930349364986400959243123353683975159667264676056779401994606790971484 : Int) * 136629305779 * 7854921616474359566572480274227177318258264267093337585104707785374439740296235002675138138638608108422336697896465 := rfl
  have hBridge22 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0) = N3.frac (-6359793609573007938595790216439392152456667371339107424930349364986400959243123353683975159667264676056779401994606790971484) (1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6359793609573007938595790216439392152456667371339107424930349364986400959243123353683975159667264676056779401994606790971484 : Int) * (1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 : Int) = (-12719587219146015877191580432878784304913334742678214849860698729972801918486246707367950319334529352113558803989213581942968 : Int) * 1 * 1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) = N3.frac (-12719587219146015877191580432878784304913334742678214849860698729972801918486246707367950319334529352113558803989213581942968) (1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5781895014728843772425971603461113545173812769767545774809096777467810335359847694133383919716862543124042720838711590749246742670053160636191939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (809647693 : Int) * (79351107563665130733208751016056533141098628736433790381902298533078714441679449632551145457313607275854001 : Int) * (5781895014728843772425971603461113545173812769767545774809096777467810335359847694133383919716862543124042720838711590749246742670053160636191939 : Int) = (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693 : Int) * 136629305779 * 42318117491434434557056021645681888546440469649541289241107041118634287892657709308797467484472934797696778984807986555913646897445041 := rfl
  have hBridge32 : ((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) = N3.frac (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693) (5781895014728843772425971603461113545173812769767545774809096777467810335359847694133383919716862543124042720838711590749246742670053160636191939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (136629305779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-809647693 : Int) * (-809647693 : Int) * (18667567197651482796841 : Int) = (655529386780222249 : Int) * 136629305779 * 136629305779 := rfl
  have hBridge37 : (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) = N3.frac (655529386780222249) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082P06LogY ^ 2) = (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogY) := pow_two q11EdgeS000G036082P06LogY
  have hBridge39 : (q11EdgeS000G036082P06LogY ^ 2) = N3.frac (655529386780222249) (18667567197651482796841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 18667567197651482796841 - (655529386780222249 : Int) * 1) * (18667567197651482796841 : Int) = (18666911668264702574592 : Int) * 1 * 18667567197651482796841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2)) = N3.frac (18666911668264702574592) (18667567197651482796841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5781895014728843772425971603461113545173812769767545774809096777467810335359847694133383919716862543124042720838711590749246742670053160636191939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18667567197651482796841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5781691977983171328384276277409923523149617243039755779538726000601778586547735935697926566438360017629279172937411980035702672414607676715040768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18666911668264702574592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693 : Int) * 18667567197651482796841 * (5781691977983171328384276277409923523149617243039755779538726000601778586547735935697926566438360017629279172937411980035702672414607676715040768 : Int) = (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693 : Int) * 5781895014728843772425971603461113545173812769767545774809096777467810335359847694133383919716862543124042720838711590749246742670053160636191939 * (18666911668264702574592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))) = N3.frac (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693) (5781691977983171328384276277409923523149617243039755779538726000601778586547735935697926566438360017629279172937411980035702672414607676715040768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5781691977983171328384276277409923523149617243039755779538726000601778586547735935697926566438360017629279172937411980035702672414607676715040768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2890845988991585664192138138704961761574808621519877889769363000300889293273867967848963283219180008814639586468705990017851336207303838357520384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693 : Int) * (2890845988991585664192138138704961761574808621519877889769363000300889293273867967848963283219180008814639586468705990017851336207303838357520384 : Int) = (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693 : Int) * 1 * 5781691977983171328384276277409923523149617243039755779538726000601778586547735935697926566438360017629279172937411980035702672414607676715040768 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2)))) = N3.frac (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693) (2890845988991585664192138138704961761574808621519877889769363000300889293273867967848963283219180008814639586468705990017851336207303838357520384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G036082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G036082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G036082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1086557264689 : Int) * 68719476736 - (67909829043 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G036082P06LogUp - q11EdgeS000G036082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086557264688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (67909829043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1086557264688 : Int) = (1 : Int) * 1099511627776 * (67909829043 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082P06LogUp - q11EdgeS000G036082P06LogDown) / q11EdgeS000G036082P06LogDown) = N3.frac (1) (1086557264688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2890845988991585664192138138704961761574808621519877889769363000300889293273867967848963283219180008814639586468705990017851336207303838357520384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12719587219146015877191580432878784304913334742678214849860698729972801918486246707367950319334529352113558803989213581942968 : Int) * 2890845988991585664192138138704961761574808621519877889769363000300889293273867967848963283219180008814639586468705990017851336207303838357520384 - (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693 : Int) * 1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235) * (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 : Int) = (-5653224073252079625198005152794410179789299654449247213873726815121946915659743671305369513615123237999378747559933947036929616579107693728210513 : Int) * 1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 * 2890845988991585664192138138704961761574808621519877889769363000300889293273867967848963283219180008814639586468705990017851336207303838357520384 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))))) = N3.frac (-5653224073252079625198005152794410179789299654449247213873726815121946915659743671305369513615123237999378747559933947036929616579107693728210513) (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5653224073252079625198005152794410179789299654449247213873726815121946915659743671305369513615123237999378747559933947036929616579107693728210513 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360) * (45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 : Int) = (30991627133623860325945955359887467542267445914818625164734121992247156017788800117353001031306153490597589305195894615389050556290980470923733689287267021225087 : Int) * 476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))))) + ((q11EdgeS000G036082P06LogK : Rat) * L2.lo)) = N3.frac (30991627133623860325945955359887467542267445914818625164734121992247156017788800117353001031306153490597589305195894615389050556290980470923733689287267021225087) (45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2890845988991585664192138138704961761574808621519877889769363000300889293273867967848963283219180008814639586468705990017851336207303838357520384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12719587219146015877191580432878784304913334742678214849860698729972801918486246707367950319334529352113558803989213581942968 : Int) * 2890845988991585664192138138704961761574808621519877889769363000300889293273867967848963283219180008814639586468705990017851336207303838357520384 + (64246441175916323722685863747561578015268548241917123429952784958704465335111549440504732624021392108403206514469693 : Int) * 1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235) * (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 : Int) = (-5653224073252079625198005131593084591736912825962912177178406070083325995827092939420950477242649677412567432193372181109870220806049543953211823 : Int) * 1073212487407352237134425314353830782728361588242484948448944555740366231287743640222944331745119282020584225970589262568171235 * 2890845988991585664192138138704961761574808621519877889769363000300889293273867967848963283219180008814639586468705990017851336207303838357520384 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))))) = N3.frac (-5653224073252079625198005131593084591736912825962912177178406070083325995827092939420950477242649677412567432193372181109870220806049543953211823) (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086557264688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5653224073252079625198005131593084591736912825962912177178406070083325995827092939420950477242649677412567432193372181109870220806049543953211823 : Int) * 1086557264688 + (1 : Int) * 476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360) * (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 : Int) = (-5653224072813087955191015637455485212603177341759446017829445025191853348910700365092985629586503386586485344203142652599665007417568360633885103 : Int) * 476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 * 1086557264688 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))))) + ((q11EdgeS000G036082P06LogUp - q11EdgeS000G036082P06LogDown) / q11EdgeS000G036082P06LogDown)) = N3.frac (-5653224072813087955191015637455485212603177341759446017829445025191853348910700365092985629586503386586485344203142652599665007417568360633885103) (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5653224072813087955191015637455485212603177341759446017829445025191853348910700365092985629586503386586485344203142652599665007417568360633885103 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360) * (45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 : Int) = (30991627133665725834071640012551894021776592138418642701536807273283616266598708812694304915566217431228308713716398231330258455473192902015735688233857934361473 : Int) * 476989588183611634591702792886318690659843422550779851811944895049646733390188214695078941731164701454415531767336488352945470474205133328990863360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))))) + ((q11EdgeS000G036082P06LogUp - q11EdgeS000G036082P06LogDown) / q11EdgeS000G036082P06LogDown)) + ((q11EdgeS000G036082P06LogK : Rat) * L2.hi)) = N3.frac (30991627133665725834071640012551894021776592138418642701536807273283616266598708812694304915566217431228308713716398231330258455473192902015735688233857934361473) (45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749092103271 : Int) * 45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 ≤ (30991627133623860325945955359887467542267445914818625164734121992247156017788800117353001031306153490597589305195894615389050556290980470923733689287267021225087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27683673574670974379788609011435957779512261656568315246914370234421590423597875912907944781828646012646436270526638894144966160243802809916775777558149057216512 rfl
  have hInt115 : (30991627133623860325945955359887467542267445914818625164734121992247156017788800117353001031306153490597589305195894615389050556290980470923733689287267021225087 : Int) * 1099511627776 < ((749092103271 : Int)+1) * 45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17805598369719478443059023671966932488798611618309218838544852087055034388546233307127507272306171249470523469858081751086802493073184545219224222441850942783487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))))) + ((q11EdgeS000G036082P06LogK : Rat) * L2.lo))) = N3.frac (749092103271) 1099511627776 := root129_rdn_cert (749092103271 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749092103273 : Int)-1) * 45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 < (30991627133665725834071640012551894021776592138418642701536807273283616266598708812694304915566217431228308713716398231330258455473192902015735688233857934361473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28226014617221408802465710302611541301659937013757261041689580487045642024107268361926901400417149722824331164953357794376886841916166531192787966116141411074047 rfl
  have hInt119 : (30991627133665725834071640012551894021776592138418642701536807273283616266598708812694304915566217431228308713716398231330258455473192902015735688233857934361473 : Int) * 1099511627776 ≤ (749092103273 : Int) * 45489271944390452822847632683402890268310873274877534085459222321476624812144109220035452054134817262116959740384720645231768653316987355136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17263257327169044020381922380791348966650936261120273043769641834430982788036840858108550653717667539292628575431362850854881811400820823943212033883858588925952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))))) + ((q11EdgeS000G036082P06LogUp - q11EdgeS000G036082P06LogDown) / q11EdgeS000G036082P06LogDown)) + ((q11EdgeS000G036082P06LogK : Rat) * L2.hi))) = N3.frac (749092103273) 1099511627776 := root129_rup_cert (749092103273 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082P06LogPositive.lo = N3.frac (749092103271) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G036082P06LogPositive.hi = N3.frac (749092103273) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749092103271 : Int) * 1099511627776 = (749092103271 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))))) + ((q11EdgeS000G036082P06LogK : Rat) * L2.lo))) = q11EdgeS000G036082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749092103273 : Int) * 1099511627776 = (749092103273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082P06LogY * q11EdgeS000G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P06LogY) * q11EdgeS000G036082P06LogP6) / ((1 : Rat) - (q11EdgeS000G036082P06LogY ^ 2))))) + ((q11EdgeS000G036082P06LogUp - q11EdgeS000G036082P06LogDown) / q11EdgeS000G036082P06LogDown)) + ((q11EdgeS000G036082P06LogK : Rat) * L2.hi))) = q11EdgeS000G036082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082P06LogValue : QI := ⟨((749092103271 : Rat) / 1099511627776), ((749092103273 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082P06LogValue_exact : logI q11EdgeS000G036082P06LogArgument = q11EdgeS000G036082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082P06LogArgument q11EdgeS000G036082P06LogK q11EdgeS000G036082P06LogPositive q11EdgeS000G036082P06LogValue q11EdgeS000G036082P06LogK_exact q11EdgeS000G036082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P06LogArgument = N3.frac (79181478545361598709827005237710636290401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (79181478545361598709827005237710636290401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79181478545361598709827005237710636290400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P06LogPositive.lo = N3.frac (749092103271) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G036082P06LogPositive.hi = N3.frac (749092103273) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G036082P06LogValue.lo = N3.frac (749092103271) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G036082P06LogValue.hi = N3.frac (749092103273) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749092103271 : Int) * 1099511627776 = (749092103271 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G036082P06LogPositive.lo = q11EdgeS000G036082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749092103273 : Int) * 1099511627776 = (749092103273 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G036082P06LogPositive.hi = q11EdgeS000G036082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082P06AtanMagnitude : Rat := ((93699872294626875067 : Rat) / 4275042990000000000)
def q11EdgeS000G036082P06AtanReduced : Rat := ((4275042990000000000 : Rat) / 93699872294626875067)
def q11EdgeS000G036082P06AtanRatio : Rat := ((4275042990000000000 : Rat) / 93699872294626875067)
def q11EdgeS000G036082P06AtanDown : Rat := ((25082528725 : Rat) / 549755813888)
def q11EdgeS000G036082P06AtanUp : Rat := ((50165057451 : Rat) / 1099511627776)
def q11EdgeS000G036082P06AtanIndex : Nat := 0
theorem q11EdgeS000G036082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082P06AtanArgument = q11EdgeS000G036082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082P06AtanArgument = N3.frac (93699872294626875067) (4275042990000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt5 : (0 : Int) * 4275042990000000000 ≤ (93699872294626875067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93699872294626875067 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082P06AtanMagnitude = N3.frac (93699872294626875067) (4275042990000000000) := rfl
  have hInt8 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93699872294626875067 : Int) * 4275042990000000000 = (93699872294626875067 : Int) * 4275042990000000000 := rfl
  have hBridge11 : q11EdgeS000G036082P06AtanArgument = q11EdgeS000G036082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082P06AtanMagnitude = q11EdgeS000G036082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G036082P06AtanMagnitude = N3.frac (93699872294626875067) (4275042990000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt5 : (1 : Int) * 4275042990000000000 < (93699872294626875067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89424829304626875066 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4275042990000000000 * (93699872294626875067 : Int) = (4275042990000000000 : Int) * 1 * (93699872294626875067 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082P06AtanMagnitude) = N3.frac (4275042990000000000) (93699872294626875067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082P06AtanReduced = N3.frac (4275042990000000000) (93699872294626875067) := rfl
  have hInt14 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4275042990000000000 : Int) * 93699872294626875067 = (4275042990000000000 : Int) * 93699872294626875067 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082P06AtanMagnitude) = q11EdgeS000G036082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082P06AtanIndex_exact : atIdx q11EdgeS000G036082P06AtanReduced = q11EdgeS000G036082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G036082P06AtanReduced = N3.frac (4275042990000000000) (93699872294626875067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (93699872294626875067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93699872294626875066 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4275042990000000000 : Int) * 8 < (1 : Int) * 93699872294626875067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59499528374626875066 rfl
  have hBridge13 : q11EdgeS000G036082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082P06AtanIndex]
theorem q11EdgeS000G036082P06AtanRatio_exact : (q11EdgeS000G036082P06AtanReduced - (q11EdgeS000G036082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082P06AtanReduced * ((q11EdgeS000G036082P06AtanIndex : Rat) / 4)) = q11EdgeS000G036082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G036082P06AtanReduced = N3.frac (4275042990000000000) (93699872294626875067) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4275042990000000000 : Int) * 1 - (0 : Int) * 93699872294626875067) * (93699872294626875067 : Int) = (4275042990000000000 : Int) * 93699872294626875067 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082P06AtanReduced - ((q11EdgeS000G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (4275042990000000000) (93699872294626875067) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4275042990000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 93699872294626875067 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082P06AtanReduced * ((q11EdgeS000G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082P06AtanReduced * ((q11EdgeS000G036082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4275042990000000000 : Int) * 1 * (93699872294626875067 : Int) = (4275042990000000000 : Int) * 93699872294626875067 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P06AtanReduced - ((q11EdgeS000G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P06AtanReduced * ((q11EdgeS000G036082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4275042990000000000) (93699872294626875067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082P06AtanRatio = N3.frac (4275042990000000000) (93699872294626875067) := rfl
  have hInt35 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (93699872294626875067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4275042990000000000 : Int) * 93699872294626875067 = (4275042990000000000 : Int) * 93699872294626875067 := rfl
  have hBridge38 : ((q11EdgeS000G036082P06AtanReduced - ((q11EdgeS000G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P06AtanReduced * ((q11EdgeS000G036082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082P06AtanDown_exact : rdn q11EdgeS000G036082P06AtanRatio = q11EdgeS000G036082P06AtanDown := by
  have hBridge1 : q11EdgeS000G036082P06AtanRatio = N3.frac (4275042990000000000) (93699872294626875067) := rfl
  have hInt2 : 0 < (93699872294626875067 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50165057450 : Int) * 93699872294626875067 ≤ (4275042990000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29657576189972400850 rfl
  have hInt4 : (4275042990000000000 : Int) * 1099511627776 < ((50165057450 : Int)+1) * 93699872294626875067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64042296104654474216 rfl
  have hBridge5 : (rdn q11EdgeS000G036082P06AtanRatio) = N3.frac (50165057450) 1099511627776 := root129_rdn_cert (50165057450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50165057450 : Int) * 549755813888 = (25082528725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082P06AtanRatio) = q11EdgeS000G036082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082P06AtanUp_exact : rup q11EdgeS000G036082P06AtanRatio = q11EdgeS000G036082P06AtanUp := by
  have hBridge1 : q11EdgeS000G036082P06AtanRatio = N3.frac (4275042990000000000) (93699872294626875067) := rfl
  have hInt2 : 0 < (93699872294626875067 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50165057451 : Int)-1) * 93699872294626875067 < (4275042990000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29657576189972400849 rfl
  have hInt4 : (4275042990000000000 : Int) * 1099511627776 ≤ (50165057451 : Int) * 93699872294626875067 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64042296104654474217 rfl
  have hBridge5 : (rup q11EdgeS000G036082P06AtanRatio) = N3.frac (50165057451) 1099511627776 := root129_rup_cert (50165057451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P06AtanUp = N3.frac (50165057451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50165057451 : Int) * 1099511627776 = (50165057451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082P06AtanRatio) = q11EdgeS000G036082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082P06AtanH0 : Rat := ((1746346703074845613372133868058027290663685178788122954054136152903765582421754514719063676188914716143568788902331808857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G036082P06AtanH1 : Rat := ((1924990855203467506312646860822771620270641981516160282897267537587925422907302244290180821379551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G036082P06AtanH2 : Rat := ((19103240460859999143824717593776771764785010887293905966790575122819026637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G036082P06AtanH3 : Rat := ((9028425239968042899724380016439413237788306289039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G036082P06AtanH4 : Rat := ((3318883804715066179311359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G036082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P06AtanP1 : Rat := ((629133247240450125625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G036082P06AtanP2 : Rat := ((395808642783313345609844571663078281640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G036082P06AtanP3 : Rat := ((249016376720101280422663154141342798836858381354072412353515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G036082P06AtanP4 : Rat := ((156664481701968547786198280892557200482645151726963535134011066177234008941650390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G036082P06AtanP5 : Rat := ((98562834100401553066819437368742761954650927438342563674504529920782171596743649757766819095611572265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G036082P06AtanP6 : Rat := ((62009155874807398926168507892372107870783621291151135438417514902589516225454151457431919791659744381244254171848297119140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G036082P06AtanH6_exact : hsum (-q11EdgeS000G036082P06AtanDown ^ 2) 6 0 = q11EdgeS000G036082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge8 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (-629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082P06AtanH5_exact : hsum (-q11EdgeS000G036082P06AtanDown ^ 2) 5 1 = q11EdgeS000G036082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge8 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (-629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-629133247240450125625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH6)) = q11EdgeS000G036082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P06AtanDown ^ 2) 5 0 q11EdgeS000G036082P06AtanH6 q11EdgeS000G036082P06AtanH5 q11EdgeS000G036082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_02763c1a3fb8d82f : q11EdgeS000G036082P06AtanH4 = N3.frac (3318883804715066179311359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanH4_exact : hsum (-q11EdgeS000G036082P06AtanDown ^ 2) 4 2 = q11EdgeS000G036082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge8 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (-629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P06AtanH4 = N3.frac (3318883804715066179311359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_02763c1a3fb8d82f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-629133247240450125625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-629133247240450125625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH5) = N3.frac (-629133247240450125625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-629133247240450125625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318883804715066179311359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH5)) = N3.frac (3318883804715066179311359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318883804715066179311359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318883804715066179311359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH5)) = q11EdgeS000G036082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P06AtanDown ^ 2) 4 1 q11EdgeS000G036082P06AtanH5 q11EdgeS000G036082P06AtanH4 q11EdgeS000G036082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4d58e6fd461b53b : q11EdgeS000G036082P06AtanH3 = N3.frac (9028425239968042899724380016439413237788306289039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanH3_exact : hsum (-q11EdgeS000G036082P06AtanDown ^ 2) 3 3 = q11EdgeS000G036082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge8 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (-629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P06AtanH3 = N3.frac (9028425239968042899724380016439413237788306289039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b4d58e6fd461b53b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P06AtanH4 = N3.frac (3318883804715066179311359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_02763c1a3fb8d82f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-629133247240450125625 : Int) * (3318883804715066179311359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2088020145274129522988555141798278047539474375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH4) = N3.frac (-2088020145274129522988555141798278047539474375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2088020145274129522988555141798278047539474375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028425239968042899724380016439413237788306289039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH4)) = N3.frac (9028425239968042899724380016439413237788306289039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028425239968042899724380016439413237788306289039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028425239968042899724380016439413237788306289039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH4)) = q11EdgeS000G036082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P06AtanDown ^ 2) 3 2 q11EdgeS000G036082P06AtanH4 q11EdgeS000G036082P06AtanH3 q11EdgeS000G036082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5520846845dddc91 : q11EdgeS000G036082P06AtanH2 = N3.frac (19103240460859999143824717593776771764785010887293905966790575122819026637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanH2_exact : hsum (-q11EdgeS000G036082P06AtanDown ^ 2) 2 4 = q11EdgeS000G036082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge8 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (-629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P06AtanH2 = N3.frac (19103240460859999143824717593776771764785010887293905966790575122819026637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5520846845dddc91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P06AtanH3 = N3.frac (9028425239968042899724380016439413237788306289039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b4d58e6fd461b53b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-629133247240450125625 : Int) * (9028425239968042899724380016439413237788306289039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5680082488688734988885131291028557881892636712481112823988405110524375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH3) = N3.frac (-5680082488688734988885131291028557881892636712481112823988405110524375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5680082488688734988885131291028557881892636712481112823988405110524375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19103240460859999143824717593776771764785010887293905966790575122819026637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH3)) = N3.frac (19103240460859999143824717593776771764785010887293905966790575122819026637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19103240460859999143824717593776771764785010887293905966790575122819026637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19103240460859999143824717593776771764785010887293905966790575122819026637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH3)) = q11EdgeS000G036082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P06AtanDown ^ 2) 2 3 q11EdgeS000G036082P06AtanH3 q11EdgeS000G036082P06AtanH2 q11EdgeS000G036082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_90934293f288d336 : q11EdgeS000G036082P06AtanH1 = N3.frac (1924990855203467506312646860822771620270641981516160282897267537587925422907302244290180821379551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanH1_exact : hsum (-q11EdgeS000G036082P06AtanDown ^ 2) 1 5 = q11EdgeS000G036082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge8 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (-629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P06AtanH1 = N3.frac (1924990855203467506312646860822771620270641981516160282897267537587925422907302244290180821379551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_90934293f288d336
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P06AtanH2 = N3.frac (19103240460859999143824717593776771764785010887293905966790575122819026637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5520846845dddc91
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-629133247240450125625 : Int) * (19103240460859999143824717593776771764785010887293905966790575122819026637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2403696740791200848486006853660170640392177329100614984633288220405657777572627019601374254625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH2) = N3.frac (-2403696740791200848486006853660170640392177329100614984633288220405657777572627019601374254625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2403696740791200848486006853660170640392177329100614984633288220405657777572627019601374254625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924990855203467506312646860822771620270641981516160282897267537587925422907302244290180821379551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH2)) = N3.frac (1924990855203467506312646860822771620270641981516160282897267537587925422907302244290180821379551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924990855203467506312646860822771620270641981516160282897267537587925422907302244290180821379551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924990855203467506312646860822771620270641981516160282897267537587925422907302244290180821379551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH2)) = q11EdgeS000G036082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P06AtanDown ^ 2) 1 4 q11EdgeS000G036082P06AtanH2 q11EdgeS000G036082P06AtanH1 q11EdgeS000G036082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_212fded05c01ec73 : q11EdgeS000G036082P06AtanH0 = N3.frac (1746346703074845613372133868058027290663685178788122954054136152903765582421754514719063676188914716143568788902331808857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanH0_exact : hsum (-q11EdgeS000G036082P06AtanDown ^ 2) 0 6 = q11EdgeS000G036082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge8 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (-629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P06AtanH0 = N3.frac (1746346703074845613372133868058027290663685178788122954054136152903765582421754514719063676188914716143568788902331808857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_212fded05c01ec73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P06AtanH1 = N3.frac (1924990855203467506312646860822771620270641981516160282897267537587925422907302244290180821379551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_90934293f288d336
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-629133247240450125625 : Int) * (1924990855203467506312646860822771620270641981516160282897267537587925422907302244290180821379551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1211075747642328650866118463542268819211417335560536562706556161340669587689770318381860747741062357486775723756094375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH1) = N3.frac (-1211075747642328650866118463542268819211417335560536562706556161340669587689770318381860747741062357486775723756094375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1211075747642328650866118463542268819211417335560536562706556161340669587689770318381860747741062357486775723756094375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746346703074845613372133868058027290663685178788122954054136152903765582421754514719063676188914716143568788902331808857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH1)) = N3.frac (1746346703074845613372133868058027290663685178788122954054136152903765582421754514719063676188914716143568788902331808857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746346703074845613372133868058027290663685178788122954054136152903765582421754514719063676188914716143568788902331808857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746346703074845613372133868058027290663685178788122954054136152903765582421754514719063676188914716143568788902331808857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P06AtanDown ^ 2)) * q11EdgeS000G036082P06AtanH1)) = q11EdgeS000G036082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P06AtanDown ^ 2) 0 5 q11EdgeS000G036082P06AtanH1 q11EdgeS000G036082P06AtanH0 q11EdgeS000G036082P06AtanH1_exact hBridge33
theorem q11EdgeS000G036082P06AtanP0_exact : (q11EdgeS000G036082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_52621a7937902c09 : q11EdgeS000G036082P06AtanP1 = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanP1_exact : (q11EdgeS000G036082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G036082P06AtanP1 = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_52621a7937902c09
  have hBridge2 : q11EdgeS000G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge10 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (629133247240450125625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P06AtanP0 * (q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629133247240450125625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (629133247240450125625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P06AtanP0 * (q11EdgeS000G036082P06AtanDown ^ 2)) = q11EdgeS000G036082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06AtanDown ^ 2) 0 q11EdgeS000G036082P06AtanP0 q11EdgeS000G036082P06AtanP1 q11EdgeS000G036082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_071b644f4df8b0a9 : q11EdgeS000G036082P06AtanP2 = N3.frac (395808642783313345609844571663078281640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanP2_exact : (q11EdgeS000G036082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G036082P06AtanP2 = N3.frac (395808642783313345609844571663078281640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_071b644f4df8b0a9
  have hBridge2 : q11EdgeS000G036082P06AtanP1 = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_52621a7937902c09
  have hBridge3 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge10 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (629133247240450125625 : Int) * (629133247240450125625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (395808642783313345609844571663078281640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P06AtanP1 * (q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (395808642783313345609844571663078281640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (395808642783313345609844571663078281640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (395808642783313345609844571663078281640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P06AtanP1 * (q11EdgeS000G036082P06AtanDown ^ 2)) = q11EdgeS000G036082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06AtanDown ^ 2) 1 q11EdgeS000G036082P06AtanP1 q11EdgeS000G036082P06AtanP2 q11EdgeS000G036082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_967d4ad27e2d5032 : q11EdgeS000G036082P06AtanP3 = N3.frac (249016376720101280422663154141342798836858381354072412353515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanP3_exact : (q11EdgeS000G036082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G036082P06AtanP3 = N3.frac (249016376720101280422663154141342798836858381354072412353515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_967d4ad27e2d5032
  have hBridge2 : q11EdgeS000G036082P06AtanP2 = N3.frac (395808642783313345609844571663078281640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_071b644f4df8b0a9
  have hBridge3 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge10 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (395808642783313345609844571663078281640625 : Int) * (629133247240450125625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (249016376720101280422663154141342798836858381354072412353515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P06AtanP2 * (q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (249016376720101280422663154141342798836858381354072412353515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249016376720101280422663154141342798836858381354072412353515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (249016376720101280422663154141342798836858381354072412353515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P06AtanP2 * (q11EdgeS000G036082P06AtanDown ^ 2)) = q11EdgeS000G036082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06AtanDown ^ 2) 2 q11EdgeS000G036082P06AtanP2 q11EdgeS000G036082P06AtanP3 q11EdgeS000G036082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f42c75355e7445d8 : q11EdgeS000G036082P06AtanP4 = N3.frac (156664481701968547786198280892557200482645151726963535134011066177234008941650390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanP4_exact : (q11EdgeS000G036082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G036082P06AtanP4 = N3.frac (156664481701968547786198280892557200482645151726963535134011066177234008941650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f42c75355e7445d8
  have hBridge2 : q11EdgeS000G036082P06AtanP3 = N3.frac (249016376720101280422663154141342798836858381354072412353515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_967d4ad27e2d5032
  have hBridge3 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge10 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249016376720101280422663154141342798836858381354072412353515625 : Int) * (629133247240450125625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (156664481701968547786198280892557200482645151726963535134011066177234008941650390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P06AtanP3 * (q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (156664481701968547786198280892557200482645151726963535134011066177234008941650390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156664481701968547786198280892557200482645151726963535134011066177234008941650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (156664481701968547786198280892557200482645151726963535134011066177234008941650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P06AtanP3 * (q11EdgeS000G036082P06AtanDown ^ 2)) = q11EdgeS000G036082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06AtanDown ^ 2) 3 q11EdgeS000G036082P06AtanP3 q11EdgeS000G036082P06AtanP4 q11EdgeS000G036082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a5eea9aba106daef : q11EdgeS000G036082P06AtanP5 = N3.frac (98562834100401553066819437368742761954650927438342563674504529920782171596743649757766819095611572265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanP5_exact : (q11EdgeS000G036082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G036082P06AtanP5 = N3.frac (98562834100401553066819437368742761954650927438342563674504529920782171596743649757766819095611572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a5eea9aba106daef
  have hBridge2 : q11EdgeS000G036082P06AtanP4 = N3.frac (156664481701968547786198280892557200482645151726963535134011066177234008941650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f42c75355e7445d8
  have hBridge3 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge10 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156664481701968547786198280892557200482645151726963535134011066177234008941650390625 : Int) * (629133247240450125625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (98562834100401553066819437368742761954650927438342563674504529920782171596743649757766819095611572265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P06AtanP4 * (q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (98562834100401553066819437368742761954650927438342563674504529920782171596743649757766819095611572265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98562834100401553066819437368742761954650927438342563674504529920782171596743649757766819095611572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (98562834100401553066819437368742761954650927438342563674504529920782171596743649757766819095611572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P06AtanP4 * (q11EdgeS000G036082P06AtanDown ^ 2)) = q11EdgeS000G036082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06AtanDown ^ 2) 4 q11EdgeS000G036082P06AtanP4 q11EdgeS000G036082P06AtanP5 q11EdgeS000G036082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_51c402a26c33fda6 : q11EdgeS000G036082P06AtanP6 = N3.frac (62009155874807398926168507892372107870783621291151135438417514902589516225454151457431919791659744381244254171848297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanP6_exact : (q11EdgeS000G036082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G036082P06AtanP6 = N3.frac (62009155874807398926168507892372107870783621291151135438417514902589516225454151457431919791659744381244254171848297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51c402a26c33fda6
  have hBridge2 : q11EdgeS000G036082P06AtanP5 = N3.frac (98562834100401553066819437368742761954650927438342563674504529920782171596743649757766819095611572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a5eea9aba106daef
  have hBridge3 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25082528725 : Int) * (25082528725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629133247240450125625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P06AtanDown ^ 2) = (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanDown) := pow_two q11EdgeS000G036082P06AtanDown
  have hBridge10 : (q11EdgeS000G036082P06AtanDown ^ 2) = N3.frac (629133247240450125625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98562834100401553066819437368742761954650927438342563674504529920782171596743649757766819095611572265625 : Int) * (629133247240450125625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (62009155874807398926168507892372107870783621291151135438417514902589516225454151457431919791659744381244254171848297119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P06AtanP5 * (q11EdgeS000G036082P06AtanDown ^ 2)) = N3.frac (62009155874807398926168507892372107870783621291151135438417514902589516225454151457431919791659744381244254171848297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62009155874807398926168507892372107870783621291151135438417514902589516225454151457431919791659744381244254171848297119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (62009155874807398926168507892372107870783621291151135438417514902589516225454151457431919791659744381244254171848297119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P06AtanP5 * (q11EdgeS000G036082P06AtanDown ^ 2)) = q11EdgeS000G036082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P06AtanDown ^ 2) 5 q11EdgeS000G036082P06AtanP5 q11EdgeS000G036082P06AtanP6 q11EdgeS000G036082P06AtanP5_exact hBridge19
def q11EdgeS000G036082P06AtanSeries : QI := ⟨((172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Rat) / (9009 * 2 ^ 507)), ((172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G036082P06AtanShifted : QI := ⟨((172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Rat) / (9009 * 2 ^ 507)), ((172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G036082P06AtanPositive : QI := ⟨((549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G036082P06AtanValue : QI := ⟨((1676978533635 : Rat) / 1099511627776), ((1676978533637 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_addf6ecb0fc32f83 : q11EdgeS000G036082P06AtanSeries.lo = N3.frac (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad1a05319382a7f3 : q11EdgeS000G036082P06AtanSeries.hi = N3.frac (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanSeries_exact : atser q11EdgeS000G036082P06AtanRatio = q11EdgeS000G036082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082P06AtanRatio q11EdgeS000G036082P06AtanDown q11EdgeS000G036082P06AtanUp q11EdgeS000G036082P06AtanH0 q11EdgeS000G036082P06AtanP6 q11EdgeS000G036082P06AtanSeries
    q11EdgeS000G036082P06AtanDown_exact q11EdgeS000G036082P06AtanUp_exact q11EdgeS000G036082P06AtanH0_exact q11EdgeS000G036082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P06AtanDown = N3.frac (25082528725) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082P06AtanUp = N3.frac (50165057451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P06AtanH0 = N3.frac (1746346703074845613372133868058027290663685178788122954054136152903765582421754514719063676188914716143568788902331808857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_212fded05c01ec73
  have hBridge7 : q11EdgeS000G036082P06AtanP6 = N3.frac (62009155874807398926168507892372107870783621291151135438417514902589516225454151457431919791659744381244254171848297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51c402a26c33fda6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25082528725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25082528725 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (25082528725 : Int) * (1746346703074845613372133868058027290663685178788122954054136152903765582421754514719063676188914716143568788902331808857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (43802791343683860922346791860110829484905807811309854683894725260269692381760012680339349963112551894246285371656198815136911917325 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanH0) = N3.frac (43802791343683860922346791860110829484905807811309854683894725260269692381760012680339349963112551894246285371656198815136911917325) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25082528725 : Int) * (62009155874807398926168507892372107870783621291151135438417514902589516225454151457431919791659744381244254171848297119140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1555346433442859087408155753400812604057728769294819942950472786087317117608807330101536742906201553868716356506585998833179473876953125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanP6) = N3.frac (1555346433442859087408155753400812604057728769294819942950472786087317117608807330101536742906201553868716356506585998833179473876953125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1555346433442859087408155753400812604057728769294819942950472786087317117608807330101536742906201553868716356506585998833179473876953125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1555346433442859087408155753400812604057728769294819942950472786087317117608807330101536742906201553868716356506585998833179473876953125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanP6) / (13 : Rat)) = N3.frac (1555346433442859087408155753400812604057728769294819942950472786087317117608807330101536742906201553868716356506585998833179473876953125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((43802791343683860922346791860110829484905807811309854683894725260269692381760012680339349963112551894246285371656198815136911917325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1555346433442859087408155753400812604057728769294819942950472786087317117608807330101536742906201553868716356506585998833179473876953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanH0) - ((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanP6) / (13 : Rat))) = N3.frac (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((43802791343683860922346791860110829484905807811309854683894725260269692381760012680339349963112551894246285371656198815136911917325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1555346433442859087408155753400812604057728769294819942950472786087317117608807330101536742906201553868716356506585998833179473876953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (172101557636357686569937733309487244190725803087678729652529036500718510641568060770859316050991573042890348486435565158140094030720518262648746483184938025 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanH0) + ((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanP6) / (13 : Rat))) = N3.frac (172101557636357686569937733309487244190725803087678729652529036500718510641568060770859316050991573042890348486435565158140094030720518262648746483184938025) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50165057451 : Int) * 549755813888 - (25082528725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G036082P06AtanUp - q11EdgeS000G036082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((172101557636357686569937733309487244190725803087678729652529036500718510641568060770859316050991573042890348486435565158140094030720518262648746483184938025 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanH0) + ((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P06AtanUp - q11EdgeS000G036082P06AtanDown)) = N3.frac (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082P06AtanSeries.lo = N3.frac (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_addf6ecb0fc32f83
  have hBridge52 : q11EdgeS000G036082P06AtanSeries.hi = N3.frac (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad1a05319382a7f3
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanH0) - ((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanP6) / (13 : Rat))) = q11EdgeS000G036082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanH0) + ((q11EdgeS000G036082P06AtanDown * q11EdgeS000G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P06AtanUp - q11EdgeS000G036082P06AtanDown)) = q11EdgeS000G036082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_54e551e9732f4c60 : q11EdgeS000G036082P06AtanShifted.lo = N3.frac (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3053c6612445dbb : q11EdgeS000G036082P06AtanShifted.hi = N3.frac (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanShifted_exact : atanS q11EdgeS000G036082P06AtanReduced = q11EdgeS000G036082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082P06AtanReduced q11EdgeS000G036082P06AtanRatio q11EdgeS000G036082P06AtanIndex q11EdgeS000G036082P06AtanSeries q11EdgeS000G036082P06AtanShifted
    q11EdgeS000G036082P06AtanIndex_exact q11EdgeS000G036082P06AtanRatio_exact q11EdgeS000G036082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P06AtanSeries.lo = N3.frac (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_addf6ecb0fc32f83
  have hBridge5 : q11EdgeS000G036082P06AtanSeries.hi = N3.frac (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad1a05319382a7f3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082P06AtanSeries.lo) = N3.frac (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082P06AtanSeries.hi) = N3.frac (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082P06AtanShifted.lo = N3.frac (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54e551e9732f4c60
  have hBridge17 : q11EdgeS000G036082P06AtanShifted.hi = N3.frac (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3053c6612445dbb
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082P06AtanSeries.lo) = q11EdgeS000G036082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082P06AtanSeries.hi) = q11EdgeS000G036082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e2edfdf2125bda0f : q11EdgeS000G036082P06AtanPositive.lo = N3.frac (549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6976dba2df00c801 : q11EdgeS000G036082P06AtanPositive.hi = N3.frac (549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P06AtanPositive_exact : atanP q11EdgeS000G036082P06AtanMagnitude = q11EdgeS000G036082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082P06AtanMagnitude q11EdgeS000G036082P06AtanReduced q11EdgeS000G036082P06AtanShifted q11EdgeS000G036082P06AtanPositive
    q11EdgeS000G036082P06AtanReduced_exact q11EdgeS000G036082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P06AtanMagnitude = N3.frac (93699872294626875067) (4275042990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt7 : (1 : Int) * 4275042990000000000 < (93699872294626875067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89424829304626875066 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082P06AtanShifted.lo = N3.frac (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54e551e9732f4c60
  have hBridge24 : q11EdgeS000G036082P06AtanShifted.hi = N3.frac (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3053c6612445dbb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (172101557639790771615078941074687050030960988054535311765232738294918967800902164041736668159348975103742277095832401196039599922525338918519682538156174377 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P06AtanShifted.hi) = N3.frac (549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (172101557636357684414227576557684549043021928874152460428516962258098069712212779253837791045184613522160422818440211496099223912592323879861995689727906775 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P06AtanShifted.lo) = N3.frac (549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082P06AtanPositive.lo = N3.frac (549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2edfdf2125bda0f
  have hBridge46 : q11EdgeS000G036082P06AtanPositive.hi = N3.frac (549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6976dba2df00c801
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P06AtanShifted.hi) = q11EdgeS000G036082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P06AtanShifted.lo) = q11EdgeS000G036082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082P06AtanValue_exact : atanI q11EdgeS000G036082P06AtanArgument = q11EdgeS000G036082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082P06AtanArgument q11EdgeS000G036082P06AtanMagnitude q11EdgeS000G036082P06AtanPositive q11EdgeS000G036082P06AtanValue
    q11EdgeS000G036082P06AtanMagnitude_exact q11EdgeS000G036082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P06AtanArgument = N3.frac (93699872294626875067) (4275042990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt7 : (0 : Int) * 4275042990000000000 ≤ (93699872294626875067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93699872294626875067 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P06AtanPositive.lo = N3.frac (549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2edfdf2125bda0f
  have hBridge10 : q11EdgeS000G036082P06AtanPositive.hi = N3.frac (549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6976dba2df00c801
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1676978533635 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 99201880985986338866634234614426171050688195271153997738563854854764145807953016518387551839055743746710180262101346268194089224969221140911416015023185742201263275114496 rfl
  have hInt13 : (549050323948487896199989416852841849798486119490817822175411180241896726958311220076185841984922617614445399318658637139604480670467956305093658741795468456624235100882471 : Int) * 1099511627776 < ((1676978533635 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 260783177443412368493580926258618760129972549269885683516990001775827521328396019918909570496931445605979494265549882732319073180083043336840496888452014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G036082P06AtanPositive.lo) = N3.frac (1676978533635) 1099511627776 := root129_rdn_cert (1676978533635 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1676978533637 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 99202109007618459328193734847002149348517010875093437649274231512239594728871150222634858434254471158109187160212887785260278139275044817373727826462527210190240871350271 rfl
  have hInt17 : (549050323948815300910732839279865333068786632549171584747184747639988439846008493981597833248514629823683987427190702993970275082871857957780711596097900685270624059931097 : Int) * 1099511627776 ≤ (1676978533637 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 260782949421780248032021426026042781832143733665946243606279625118352072407477886214662263901732718194580487367438341215252884265777219660378185077012672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G036082P06AtanPositive.hi) = N3.frac (1676978533637) 1099511627776 := root129_rup_cert (1676978533637 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082P06AtanValue.lo = N3.frac (1676978533635) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082P06AtanValue.hi = N3.frac (1676978533637) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676978533635 : Int) * 1099511627776 = (1676978533635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082P06AtanPositive.lo) = q11EdgeS000G036082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676978533637 : Int) * 1099511627776 = (1676978533637 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082P06AtanPositive.hi) = q11EdgeS000G036082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082P06 : EV := ⟨⟨((-910686294895 : Rat) / 1099511627776), ((-910686294893 : Rat) / 1099511627776)⟩, ⟨((749092103271 : Rat) / 2199023255552), ((749092103273 : Rat) / 2199023255552)⟩, ⟨((1676978533635 : Rat) / 1099511627776), ((1676978533637 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082P06AtU_exact : edge q11EdgeS000G036082P06U q11EdgeS000G036082Y = q11EdgeS000G036082P06 := by
  refine q11Edge082_exact q11EdgeS000G036082P06U q11EdgeS000G036082Y q11EdgeS000G036082P06LogArgument q11EdgeS000G036082P06AtanArgument q11EdgeS000G036082P06LogValue q11EdgeS000G036082P06AtanValue q11EdgeS000G036082P06
    q11EdgeS000G036082P06LogArgument_exact q11EdgeS000G036082P06AtanArgument_exact q11EdgeS000G036082P06LogValue_exact q11EdgeS000G036082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P06U = N3.frac (281099616883880625201) (200156827609215245000) := rfl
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
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (281099616883880625201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281099616883880625201 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082P06LogValue.lo = N3.frac (749092103271) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G036082P06LogValue.hi = N3.frac (749092103273) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749092103271 : Int) * (2199023255552 : Int) = (749092103271 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.lo) = N3.frac (749092103271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749092103273 : Int) * (2199023255552 : Int) = (749092103273 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.hi) = N3.frac (749092103273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082P06AtanValue.lo = N3.frac (1676978533635) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082P06AtanValue.hi = N3.frac (1676978533637) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749092103271 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449931152281 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449931152281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (281099616883880625201 : Int) * (-1449931152281 : Int) * (440149518670176944895809290240000 : Int) = (-407575091414192677472536617233481 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.lo) - (1 : Rat))) = N3.frac (-407575091414192677472536617233481) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1676978533635 : Int) * (343866811461075738199851008 : Int) = (33605415584047434228046875 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082P06AtanValue.lo) = N3.frac (33605415584047434228046875) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-407575091414192677472536617233481 : Int) * 343866811461075738199851008 + (33605415584047434228046875 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (-364560159466611961660636617233481 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P06AtanValue.lo)) = N3.frac (-364560159466611961660636617233481) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749092103273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449931152279 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449931152279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (281099616883880625201 : Int) * (-1449931152279 : Int) * (440149518670176944895809290240000 : Int) = (-407575091413630478238768855983079 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.hi) - (1 : Rat))) = N3.frac (-407575091413630478238768855983079) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1676978533637 : Int) * (343866811461075738199851008 : Int) = (33605415584087512756078125 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082P06AtanValue.hi) = N3.frac (33605415584087512756078125) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-407575091413630478238768855983079 : Int) * 343866811461075738199851008 + (33605415584087512756078125 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (-364560159465998461910988855983079 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P06AtanValue.hi)) = N3.frac (-364560159465998461910988855983079) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-910686294895 : Int) * 440149518670176944895809290240000 ≤ (-364560159466611961660636617233481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148415591976073222370337168031744 rfl
  have hInt80 : (-364560159466611961660636617233481 : Int) * 1099511627776 < ((-910686294895 : Int)+1) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291733926694103722525472122208255 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P06AtanValue.lo))) = N3.frac (-910686294895) 1099511627776 := root129_rdn_cert (-910686294895 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-910686294893 : Int)-1) * 440149518670176944895809290240000 < (-364560159465998461910988855983079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382816181681274732538248032157695 rfl
  have hInt84 : (-364560159465998461910988855983079 : Int) * 1099511627776 ≤ (-910686294893 : Int) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57333336988902212357561258082304 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P06AtanValue.hi))) = N3.frac (-910686294893) 1099511627776 := root129_rup_cert (-910686294893 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082P06.g.lo = N3.frac (-910686294895) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-910686294895 : Int) * 1099511627776 = (-910686294895 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P06AtanValue.lo))) = q11EdgeS000G036082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082P06.g.hi = N3.frac (-910686294893) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-910686294893 : Int) * 1099511627776 = (-910686294893 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P06AtanValue.hi))) = q11EdgeS000G036082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082P06.l.lo = N3.frac (749092103271) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749092103271 : Int) * 2199023255552 = (749092103271 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.lo) = q11EdgeS000G036082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082P06.l.hi = N3.frac (749092103273) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749092103273 : Int) * 2199023255552 = (749092103273 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P06LogValue.hi) = q11EdgeS000G036082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082P06.a.lo = N3.frac (1676978533635) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1676978533635 : Int) * 1099511627776 = (1676978533635 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082P06AtanValue.lo = q11EdgeS000G036082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082P06.a.hi = N3.frac (1676978533637) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1676978533637 : Int) * 1099511627776 = (1676978533637 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082P06AtanValue.hi = q11EdgeS000G036082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082P06_exact : edge (q11EdgeS000G036082X - pinnedEdge 6) q11EdgeS000G036082Y = q11EdgeS000G036082P06 := by
  rw [q11EdgeS000G036082P06U_exact]
  exact q11EdgeS000G036082P06AtU_exact

end Li2Lean.P0.Q11Data
end
