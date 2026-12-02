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
def q11EdgeS000G036082P03U : Rat := ((89039606809334085519 : Rat) / 50039206902303811250)
def q11EdgeS000G036082P03LogArgument : Rat := ((7938331826579383677792043010876005499361 : Rat) / 2503922227411569385599902796275626562500)
def q11EdgeS000G036082P03AtanArgument : Rat := ((29679868936444695173 : Rat) / 1068760747500000000)
theorem q11EdgeS000G036082P03U_exact : q11EdgeS000G036082X - pinnedEdge 3 = q11EdgeS000G036082P03U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50039206902303811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 32 - (20 : Int) * 200156827609215245000) * (50039206902303811250 : Int) = (89039606809334085519 : Int) * 200156827609215245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G036082X - pinnedEdge 3) = N3.frac (89039606809334085519) (50039206902303811250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082P03U = N3.frac (89039606809334085519) (50039206902303811250) := rfl
  have hInt9 : (50039206902303811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50039206902303811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89039606809334085519 : Int) * 50039206902303811250 = (89039606809334085519 : Int) * 50039206902303811250 := rfl
  have hBridge12 : (q11EdgeS000G036082X - pinnedEdge 3) = q11EdgeS000G036082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082P03LogArgument_exact : q11EdgeS000G036082P03U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082P03LogArgument := by
  have hBridge1 : q11EdgeS000G036082P03U = N3.frac (89039606809334085519) (50039206902303811250) := rfl
  have hInt2 : (50039206902303811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50039206902303811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503922227411569385599902796275626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89039606809334085519 : Int) * (89039606809334085519 : Int) * (2503922227411569385599902796275626562500 : Int) = (7928051580760812848985793010876005499361 : Int) * 50039206902303811250 * 50039206902303811250 := rfl
  have hBridge6 : (q11EdgeS000G036082P03U * q11EdgeS000G036082P03U) = N3.frac (7928051580760812848985793010876005499361) (2503922227411569385599902796275626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03U ^ 2) = (q11EdgeS000G036082P03U * q11EdgeS000G036082P03U) := pow_two q11EdgeS000G036082P03U
  have hBridge8 : (q11EdgeS000G036082P03U ^ 2) = N3.frac (7928051580760812848985793010876005499361) (2503922227411569385599902796275626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (2503922227411569385599902796275626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2503922227411569385599902796275626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7928051580760812848985793010876005499361 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 2503922227411569385599902796275626562500) * (2503922227411569385599902796275626562500 : Int) = (7938331826579383677792043010876005499361 : Int) * 2503922227411569385599902796275626562500 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082P03U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (7938331826579383677792043010876005499361) (2503922227411569385599902796275626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082P03LogArgument = N3.frac (7938331826579383677792043010876005499361) (2503922227411569385599902796275626562500) := rfl
  have hInt23 : (2503922227411569385599902796275626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503922227411569385599902796275626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7938331826579383677792043010876005499361 : Int) * 2503922227411569385599902796275626562500 = (7938331826579383677792043010876005499361 : Int) * 2503922227411569385599902796275626562500 := rfl
  have hBridge26 : ((q11EdgeS000G036082P03U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082P03AtanArgument_exact : q11EdgeS000G036082P03U / q11EdgeS000G036082Y = q11EdgeS000G036082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G036082P03U = N3.frac (89039606809334085519) (50039206902303811250) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (50039206902303811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1068760747500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89039606809334085519 : Int) * 40031365521843049 * (1068760747500000000 : Int) = (29679868936444695173 : Int) * 50039206902303811250 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082P03U / q11EdgeS000G036082Y) = N3.frac (29679868936444695173) (1068760747500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082P03AtanArgument = N3.frac (29679868936444695173) (1068760747500000000) := rfl
  have hInt10 : (1068760747500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1068760747500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29679868936444695173 : Int) * 1068760747500000000 = (29679868936444695173 : Int) * 1068760747500000000 := rfl
  have hBridge13 : (q11EdgeS000G036082P03U / q11EdgeS000G036082Y) = q11EdgeS000G036082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082P03LogK : Int := 2
def q11EdgeS000G036082P03LogDown : Rat := ((871461586637 : Rat) / 1099511627776)
def q11EdgeS000G036082P03LogUp : Rat := ((435730793319 : Rat) / 549755813888)
def q11EdgeS000G036082P03LogY : Rat := ((-228050041139 : Rat) / 1970973214413)
theorem q11EdgeS000G036082P03LogK_exact : logRed q11EdgeS000G036082P03LogArgument = q11EdgeS000G036082P03LogK := by
  have hBridge1 : q11EdgeS000G036082P03LogArgument = N3.frac (7938331826579383677792043010876005499361) (2503922227411569385599902796275626562500) := rfl
  have hInt2 : (2503922227411569385599902796275626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-570623972810324681440104834309702385759 : Int) * 7938331826579383677792043010876005499361 + (1809082724207474448355132449534255466144 : Int) * 2503922227411569385599902796275626562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082P03LogArgument.num = (7938331826579383677792043010876005499361 : Int) ∧ q11EdgeS000G036082P03LogArgument.den = (2503922227411569385599902796275626562500 : Nat) := N3.canonical hInt2 (-570623972810324681440104834309702385759) (1809082724207474448355132449534255466144) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7938331826579383677792043010876005499361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7938331826579383677792043010876005499361 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7938331826579383677792043010876005499361 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503922227411569385599902796275626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503922227411569385599902796275626562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503922227411569385599902796275626562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503922227411569385599902796275626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7938331826579383677792043010876005499361 : Int) * 1 * (10015688909646277542399611185102506250000 : Int) = (7938331826579383677792043010876005499361 : Int) * 2503922227411569385599902796275626562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082P03LogArgument / pow2z (2 : Int)) = N3.frac (7938331826579383677792043010876005499361) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10015688909646277542399611185102506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10015688909646277542399611185102506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7938331826579383677792043010876005499361 : Int) * 3 ≤ (4 : Int) * 10015688909646277542399611185102506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16247760158846959136222315707782008501917 rfl
  have hBridge42 : (q11EdgeS000G036082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10015688909646277542399611185102506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10015688909646277542399611185102506249999 rfl
  have hInt45 : (2 : Int) * 10015688909646277542399611185102506250000 ≤ (7938331826579383677792043010876005499361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3783617660445595948576906662423003998083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G036082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7938331826579383677792043010876005499361 : Int) - (Nat.log2 2503922227411569385599902796275626562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G036082P03LogDown_exact : rdn (q11EdgeS000G036082P03LogArgument / pow2z q11EdgeS000G036082P03LogK) = q11EdgeS000G036082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P03LogArgument = N3.frac (7938331826579383677792043010876005499361) (2503922227411569385599902796275626562500) := rfl
  have hInt10 : (2503922227411569385599902796275626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7938331826579383677792043010876005499361 : Int) * 1 * (10015688909646277542399611185102506250000 : Int) = (7938331826579383677792043010876005499361 : Int) * 2503922227411569385599902796275626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P03LogArgument / pow2z q11EdgeS000G036082P03LogK) = N3.frac (7938331826579383677792043010876005499361) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10015688909646277542399611185102506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871461586637 : Int) * 10015688909646277542399611185102506250000 ≤ (7938331826579383677792043010876005499361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5375928111548508847558884192931856601136 rfl
  have hInt18 : (7938331826579383677792043010876005499361 : Int) * 1099511627776 < ((871461586637 : Int)+1) * 10015688909646277542399611185102506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4639760798097768694840726992170649648863 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082P03LogArgument / pow2z q11EdgeS000G036082P03LogK)) = N3.frac (871461586637) 1099511627776 := root129_rdn_cert (871461586637 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P03LogDown = N3.frac (871461586637) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871461586637 : Int) * 1099511627776 = (871461586637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082P03LogArgument / pow2z q11EdgeS000G036082P03LogK)) = q11EdgeS000G036082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P03LogUp_exact : rup (q11EdgeS000G036082P03LogArgument / pow2z q11EdgeS000G036082P03LogK) = q11EdgeS000G036082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P03LogArgument = N3.frac (7938331826579383677792043010876005499361) (2503922227411569385599902796275626562500) := rfl
  have hInt10 : (2503922227411569385599902796275626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7938331826579383677792043010876005499361 : Int) * 1 * (10015688909646277542399611185102506250000 : Int) = (7938331826579383677792043010876005499361 : Int) * 2503922227411569385599902796275626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P03LogArgument / pow2z q11EdgeS000G036082P03LogK) = N3.frac (7938331826579383677792043010876005499361) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10015688909646277542399611185102506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871461586638 : Int)-1) * 10015688909646277542399611185102506250000 < (7938331826579383677792043010876005499361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5375928111548508847558884192931856601135 rfl
  have hInt18 : (7938331826579383677792043010876005499361 : Int) * 1099511627776 ≤ (871461586638 : Int) * 10015688909646277542399611185102506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4639760798097768694840726992170649648864 rfl
  have hBridge19 : (rup (q11EdgeS000G036082P03LogArgument / pow2z q11EdgeS000G036082P03LogK)) = N3.frac (871461586638) 1099511627776 := root129_rup_cert (871461586638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P03LogUp = N3.frac (435730793319) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871461586638 : Int) * 549755813888 = (435730793319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082P03LogArgument / pow2z q11EdgeS000G036082P03LogK)) = q11EdgeS000G036082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P03LogY_exact : logCoordinate q11EdgeS000G036082P03LogDown = q11EdgeS000G036082P03LogY := by
  have hBridge1 : q11EdgeS000G036082P03LogDown = N3.frac (871461586637) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871461586637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-228050041139 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082P03LogDown - (1 : Rat)) = N3.frac (-228050041139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871461586637 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1970973214413 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082P03LogDown + (1 : Rat)) = N3.frac (1970973214413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-228050041139 : Int) * 1099511627776 * (1970973214413 : Int) = (-228050041139 : Int) * 1099511627776 * (1970973214413 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082P03LogDown - (1 : Rat)) / (q11EdgeS000G036082P03LogDown + (1 : Rat))) = N3.frac (-228050041139) (1970973214413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082P03LogDown = ((q11EdgeS000G036082P03LogDown - (1 : Rat)) / (q11EdgeS000G036082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082P03LogDown = N3.frac (-228050041139) (1970973214413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt23 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-228050041139 : Int) * 1970973214413 = (-228050041139 : Int) * 1970973214413 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082P03LogDown = q11EdgeS000G036082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082P03LogH0 : Rat := ((5430962136792102710703467485772585754259954114082366716052023053784956628810996222430204609252405275137975351148294601499796 : Rat) / 5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855)
def q11EdgeS000G036082P03LogH1 : Rat := ((467684172288544765033484840604582756482084421523137061492574146859065953468669446470531435609115221 : Rat) / 1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295)
def q11EdgeS000G036082P03LogH2 : Rat := ((72345415212640713995262260641530450453060628019624315614759079592286219936 : Rat) / 358265107928761460020716299987096856189549716934295289829347323999061090055)
def q11EdgeS000G036082P03LogH3 : Rat := ((2662703122655068854830823037479079024333077276185 : Rat) / 18444762380892523072388066888349108947209852374819)
def q11EdgeS000G036082P03LogH4 : Rat := ((533335196575804280395508 : Rat) / 4748009947918738931142251)
def q11EdgeS000G036082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P03LogP1 : Rat := ((52006821263499592417321 : Rat) / 3884735411933513670934569)
def q11EdgeS000G036082P03LogP2 : Rat := ((2704709457933593342273176297176290640220817041 : Rat) / 15091169220730246150135691090467452774989879215761)
def q11EdgeS000G036082P03LogP3 : Rat := ((140663341348449258611167877265893566810746973610547527477738860367161 : Rat) / 58625199479251875276117212725161303740108135498339229244802289381664542009)
def q11EdgeS000G036082P03LogP4 : Rat := ((7315453251835432333548592145538711490118278811392006930169124556979219909010352645595995681 : Rat) / 227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121)
def q11EdgeS000G036082P03LogP5 : Rat := ((380453469729692201035075864057914116429911715592395981559754170571183126393852124932017463237314936190028665590601 : Rat) / 884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849)
def q11EdgeS000G036082P03LogP6 : Rat := ((19786175599310354891856672882869619983010306353451657411361002459068019598888773940810249097185510335723187433477339826607755287727199921 : Rat) / 3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081)
theorem q11EdgeS000G036082P03LogH6_exact : hsum (q11EdgeS000G036082P03LogY ^ 2) 6 0 = q11EdgeS000G036082P03LogH6 := by
  have hBridge1 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt2 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge6 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge8 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082P03LogH5_exact : hsum (q11EdgeS000G036082P03LogY ^ 2) 5 1 = q11EdgeS000G036082P03LogH5 := by
  have hBridge1 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt2 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge6 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge8 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52006821263499592417321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3884735411933513670934569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH6)) = q11EdgeS000G036082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 5 0 q11EdgeS000G036082P03LogH6 q11EdgeS000G036082P03LogH5 q11EdgeS000G036082P03LogH6_exact hBridge32
theorem q11EdgeS000G036082P03LogH4_exact : hsum (q11EdgeS000G036082P03LogY ^ 2) 4 2 = q11EdgeS000G036082P03LogH4 := by
  have hBridge1 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt2 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge6 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge8 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P03LogH4 = N3.frac (533335196575804280395508) (4748009947918738931142251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42732089531268650380280259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52006821263499592417321 : Int) * (1 : Int) * (42732089531268650380280259 : Int) = (52006821263499592417321 : Int) * 3884735411933513670934569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH5) = N3.frac (52006821263499592417321) (42732089531268650380280259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42732089531268650380280259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4748009947918738931142251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42732089531268650380280259 + (52006821263499592417321 : Int) * 9) * (4748009947918738931142251 : Int) = (533335196575804280395508 : Int) * 9 * 42732089531268650380280259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH5)) = N3.frac (533335196575804280395508) (4748009947918738931142251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4748009947918738931142251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4748009947918738931142251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (533335196575804280395508 : Int) * 4748009947918738931142251 = (533335196575804280395508 : Int) * 4748009947918738931142251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH5)) = q11EdgeS000G036082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 4 1 q11EdgeS000G036082P03LogH5 q11EdgeS000G036082P03LogH4 q11EdgeS000G036082P03LogH5_exact hBridge32
theorem q11EdgeS000G036082P03LogH3_exact : hsum (q11EdgeS000G036082P03LogY ^ 2) 3 3 = q11EdgeS000G036082P03LogH3 := by
  have hBridge1 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt2 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge6 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge8 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P03LogH3 = N3.frac (2662703122655068854830823037479079024333077276185) (18444762380892523072388066888349108947209852374819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P03LogH4 = N3.frac (533335196575804280395508) (4748009947918738931142251) := rfl
  have hInt19 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4748009947918738931142251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18444762380892523072388066888349108947209852374819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52006821263499592417321 : Int) * (533335196575804280395508 : Int) * (18444762380892523072388066888349108947209852374819 : Int) = (27737068241851273061099196286349174731669794068 : Int) * 3884735411933513670934569 * 4748009947918738931142251 := rfl
  have hBridge23 : ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH4) = N3.frac (27737068241851273061099196286349174731669794068) (18444762380892523072388066888349108947209852374819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18444762380892523072388066888349108947209852374819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18444762380892523072388066888349108947209852374819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18444762380892523072388066888349108947209852374819 + (27737068241851273061099196286349174731669794068 : Int) * 7) * (18444762380892523072388066888349108947209852374819 : Int) = (2662703122655068854830823037479079024333077276185 : Int) * 7 * 18444762380892523072388066888349108947209852374819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH4)) = N3.frac (2662703122655068854830823037479079024333077276185) (18444762380892523072388066888349108947209852374819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18444762380892523072388066888349108947209852374819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18444762380892523072388066888349108947209852374819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2662703122655068854830823037479079024333077276185 : Int) * 18444762380892523072388066888349108947209852374819 = (2662703122655068854830823037479079024333077276185 : Int) * 18444762380892523072388066888349108947209852374819 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH4)) = q11EdgeS000G036082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 3 2 q11EdgeS000G036082P03LogH4 q11EdgeS000G036082P03LogH3 q11EdgeS000G036082P03LogH4_exact hBridge32
theorem q11EdgeS000G036082P03LogH2_exact : hsum (q11EdgeS000G036082P03LogY ^ 2) 2 4 = q11EdgeS000G036082P03LogH2 := by
  have hBridge1 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt2 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge6 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge8 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P03LogH2 = N3.frac (72345415212640713995262260641530450453060628019624315614759079592286219936) (358265107928761460020716299987096856189549716934295289829347323999061090055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P03LogH3 = N3.frac (2662703122655068854830823037479079024333077276185) (18444762380892523072388066888349108947209852374819) := rfl
  have hInt19 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18444762380892523072388066888349108947209852374819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71653021585752292004143259997419371237909943386859057965869464799812218011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52006821263499592417321 : Int) * (2662703122655068854830823037479079024333077276185 : Int) * (71653021585752292004143259997419371237909943386859057965869464799812218011 : Int) = (138478725377684398223800128822215843030136926553051529777922958494800385 : Int) * 3884735411933513670934569 * 18444762380892523072388066888349108947209852374819 := rfl
  have hBridge23 : ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH3) = N3.frac (138478725377684398223800128822215843030136926553051529777922958494800385) (71653021585752292004143259997419371237909943386859057965869464799812218011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71653021585752292004143259997419371237909943386859057965869464799812218011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (358265107928761460020716299987096856189549716934295289829347323999061090055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71653021585752292004143259997419371237909943386859057965869464799812218011 + (138478725377684398223800128822215843030136926553051529777922958494800385 : Int) * 5) * (358265107928761460020716299987096856189549716934295289829347323999061090055 : Int) = (72345415212640713995262260641530450453060628019624315614759079592286219936 : Int) * 5 * 71653021585752292004143259997419371237909943386859057965869464799812218011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH3)) = N3.frac (72345415212640713995262260641530450453060628019624315614759079592286219936) (358265107928761460020716299987096856189549716934295289829347323999061090055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358265107928761460020716299987096856189549716934295289829347323999061090055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358265107928761460020716299987096856189549716934295289829347323999061090055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72345415212640713995262260641530450453060628019624315614759079592286219936 : Int) * 358265107928761460020716299987096856189549716934295289829347323999061090055 = (72345415212640713995262260641530450453060628019624315614759079592286219936 : Int) * 358265107928761460020716299987096856189549716934295289829347323999061090055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH3)) = q11EdgeS000G036082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 2 3 q11EdgeS000G036082P03LogH3 q11EdgeS000G036082P03LogH2 q11EdgeS000G036082P03LogH3_exact hBridge32
theorem q11EdgeS000G036082P03LogH1_exact : hsum (q11EdgeS000G036082P03LogY ^ 2) 1 5 = q11EdgeS000G036082P03LogH1 := by
  have hBridge1 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt2 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge6 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge8 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P03LogH1 = N3.frac (467684172288544765033484840604582756482084421523137061492574146859065953468669446470531435609115221) (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P03LogH2 = N3.frac (72345415212640713995262260641530450453060628019624315614759079592286219936) (358265107928761460020716299987096856189549716934295289829347323999061090055) := rfl
  have hInt19 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358265107928761460020716299987096856189549716934295289829347323999061090055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52006821263499592417321 : Int) * (72345415212640713995262260641530450453060628019624315614759079592286219936 : Int) * (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 : Int) = (3762455078197469971856481639534150320019466806706006017380769914026668088508002610890743701911456 : Int) * 3884735411933513670934569 * 358265107928761460020716299987096856189549716934295289829347323999061090055 := rfl
  have hBridge23 : ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH2) = N3.frac (3762455078197469971856481639534150320019466806706006017380769914026668088508002610890743701911456) (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 + (3762455078197469971856481639534150320019466806706006017380769914026668088508002610890743701911456 : Int) * 3) * (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 : Int) = (467684172288544765033484840604582756482084421523137061492574146859065953468669446470531435609115221 : Int) * 3 * 1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH2)) = N3.frac (467684172288544765033484840604582756482084421523137061492574146859065953468669446470531435609115221) (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (467684172288544765033484840604582756482084421523137061492574146859065953468669446470531435609115221 : Int) * 1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 = (467684172288544765033484840604582756482084421523137061492574146859065953468669446470531435609115221 : Int) * 1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH2)) = q11EdgeS000G036082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 1 4 q11EdgeS000G036082P03LogH2 q11EdgeS000G036082P03LogH1 q11EdgeS000G036082P03LogH2_exact hBridge32
theorem q11EdgeS000G036082P03LogH0_exact : hsum (q11EdgeS000G036082P03LogY ^ 2) 0 6 = q11EdgeS000G036082P03LogH0 := by
  have hBridge1 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt2 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge6 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge8 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P03LogH0 = N3.frac (5430962136792102710703467485772585754259954114082366716052023053784956628810996222430204609252405275137975351148294601499796) (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P03LogH1 = N3.frac (467684172288544765033484840604582756482084421523137061492574146859065953468669446470531435609115221) (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295) := rfl
  have hInt19 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52006821263499592417321 : Int) * (467684172288544765033484840604582756482084421523137061492574146859065953468669446470531435609115221 : Int) * (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 : Int) = (24322767155978096723647183435222978922081871046252017414272883622756435635493916792219656841945756643627222454321405142941 : Int) * 3884735411933513670934569 * 1391765151631041885184885076895145818486194864149293166425580130835117856140484331578922075721611295 := rfl
  have hBridge23 : ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH1) = N3.frac (24322767155978096723647183435222978922081871046252017414272883622756435635493916792219656841945756643627222454321405142941) (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 + (24322767155978096723647183435222978922081871046252017414272883622756435635493916792219656841945756643627222454321405142941 : Int) * 1) * (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 : Int) = (5430962136792102710703467485772585754259954114082366716052023053784956628810996222430204609252405275137975351148294601499796 : Int) * 1 * 5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH1)) = N3.frac (5430962136792102710703467485772585754259954114082366716052023053784956628810996222430204609252405275137975351148294601499796) (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5430962136792102710703467485772585754259954114082366716052023053784956628810996222430204609252405275137975351148294601499796 : Int) * 5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 = (5430962136792102710703467485772585754259954114082366716052023053784956628810996222430204609252405275137975351148294601499796 : Int) * 5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P03LogY ^ 2) * q11EdgeS000G036082P03LogH1)) = q11EdgeS000G036082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 0 5 q11EdgeS000G036082P03LogH1 q11EdgeS000G036082P03LogH0 q11EdgeS000G036082P03LogH1_exact hBridge32
theorem q11EdgeS000G036082P03LogP0_exact : (q11EdgeS000G036082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P03LogP0 := by
  have hBridge1 : q11EdgeS000G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082P03LogP1_exact : (q11EdgeS000G036082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P03LogP1 := by
  have hBridge1 : q11EdgeS000G036082P03LogP1 = N3.frac (52006821263499592417321) (3884735411933513670934569) := rfl
  have hBridge2 : q11EdgeS000G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt4 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge8 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge10 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52006821263499592417321 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1 * 3884735411933513670934569 := rfl
  have hBridge15 : (q11EdgeS000G036082P03LogP0 * (q11EdgeS000G036082P03LogY ^ 2)) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52006821263499592417321 : Int) * 3884735411933513670934569 = (52006821263499592417321 : Int) * 3884735411933513670934569 := rfl
  have hBridge19 : (q11EdgeS000G036082P03LogP0 * (q11EdgeS000G036082P03LogY ^ 2)) = q11EdgeS000G036082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 0 q11EdgeS000G036082P03LogP0 q11EdgeS000G036082P03LogP1 q11EdgeS000G036082P03LogP0_exact hBridge19
theorem q11EdgeS000G036082P03LogP2_exact : (q11EdgeS000G036082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P03LogP2 := by
  have hBridge1 : q11EdgeS000G036082P03LogP2 = N3.frac (2704709457933593342273176297176290640220817041) (15091169220730246150135691090467452774989879215761) := rfl
  have hBridge2 : q11EdgeS000G036082P03LogP1 = N3.frac (52006821263499592417321) (3884735411933513670934569) := rfl
  have hBridge3 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt4 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge8 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge10 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge9.trans hBridge8
  have hInt11 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15091169220730246150135691090467452774989879215761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52006821263499592417321 : Int) * (52006821263499592417321 : Int) * (15091169220730246150135691090467452774989879215761 : Int) = (2704709457933593342273176297176290640220817041 : Int) * 3884735411933513670934569 * 3884735411933513670934569 := rfl
  have hBridge15 : (q11EdgeS000G036082P03LogP1 * (q11EdgeS000G036082P03LogY ^ 2)) = N3.frac (2704709457933593342273176297176290640220817041) (15091169220730246150135691090467452774989879215761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15091169220730246150135691090467452774989879215761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15091169220730246150135691090467452774989879215761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2704709457933593342273176297176290640220817041 : Int) * 15091169220730246150135691090467452774989879215761 = (2704709457933593342273176297176290640220817041 : Int) * 15091169220730246150135691090467452774989879215761 := rfl
  have hBridge19 : (q11EdgeS000G036082P03LogP1 * (q11EdgeS000G036082P03LogY ^ 2)) = q11EdgeS000G036082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 1 q11EdgeS000G036082P03LogP1 q11EdgeS000G036082P03LogP2 q11EdgeS000G036082P03LogP1_exact hBridge19
theorem q11EdgeS000G036082P03LogP3_exact : (q11EdgeS000G036082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P03LogP3 := by
  have hBridge1 : q11EdgeS000G036082P03LogP3 = N3.frac (140663341348449258611167877265893566810746973610547527477738860367161) (58625199479251875276117212725161303740108135498339229244802289381664542009) := rfl
  have hBridge2 : q11EdgeS000G036082P03LogP2 = N3.frac (2704709457933593342273176297176290640220817041) (15091169220730246150135691090467452774989879215761) := rfl
  have hBridge3 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt4 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge8 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge10 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge9.trans hBridge8
  have hInt11 : (15091169220730246150135691090467452774989879215761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58625199479251875276117212725161303740108135498339229244802289381664542009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2704709457933593342273176297176290640220817041 : Int) * (52006821263499592417321 : Int) * (58625199479251875276117212725161303740108135498339229244802289381664542009 : Int) = (140663341348449258611167877265893566810746973610547527477738860367161 : Int) * 15091169220730246150135691090467452774989879215761 * 3884735411933513670934569 := rfl
  have hBridge15 : (q11EdgeS000G036082P03LogP2 * (q11EdgeS000G036082P03LogY ^ 2)) = N3.frac (140663341348449258611167877265893566810746973610547527477738860367161) (58625199479251875276117212725161303740108135498339229244802289381664542009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58625199479251875276117212725161303740108135498339229244802289381664542009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58625199479251875276117212725161303740108135498339229244802289381664542009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140663341348449258611167877265893566810746973610547527477738860367161 : Int) * 58625199479251875276117212725161303740108135498339229244802289381664542009 = (140663341348449258611167877265893566810746973610547527477738860367161 : Int) * 58625199479251875276117212725161303740108135498339229244802289381664542009 := rfl
  have hBridge19 : (q11EdgeS000G036082P03LogP2 * (q11EdgeS000G036082P03LogY ^ 2)) = q11EdgeS000G036082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 2 q11EdgeS000G036082P03LogP2 q11EdgeS000G036082P03LogP3 q11EdgeS000G036082P03LogP2_exact hBridge19
theorem q11EdgeS000G036082P03LogP4_exact : (q11EdgeS000G036082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P03LogP4 := by
  have hBridge1 : q11EdgeS000G036082P03LogP4 = N3.frac (7315453251835432333548592145538711490118278811392006930169124556979219909010352645595995681) (227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121) := rfl
  have hBridge2 : q11EdgeS000G036082P03LogP3 = N3.frac (140663341348449258611167877265893566810746973610547527477738860367161) (58625199479251875276117212725161303740108135498339229244802289381664542009) := rfl
  have hBridge3 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt4 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge8 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge10 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge9.trans hBridge8
  have hInt11 : (58625199479251875276117212725161303740108135498339229244802289381664542009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140663341348449258611167877265893566810746973610547527477738860367161 : Int) * (52006821263499592417321 : Int) * (227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121 : Int) = (7315453251835432333548592145538711490118278811392006930169124556979219909010352645595995681 : Int) * 58625199479251875276117212725161303740108135498339229244802289381664542009 * 3884735411933513670934569 := rfl
  have hBridge15 : (q11EdgeS000G036082P03LogP3 * (q11EdgeS000G036082P03LogY ^ 2)) = N3.frac (7315453251835432333548592145538711490118278811392006930169124556979219909010352645595995681) (227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7315453251835432333548592145538711490118278811392006930169124556979219909010352645595995681 : Int) * 227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121 = (7315453251835432333548592145538711490118278811392006930169124556979219909010352645595995681 : Int) * 227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121 := rfl
  have hBridge19 : (q11EdgeS000G036082P03LogP3 * (q11EdgeS000G036082P03LogY ^ 2)) = q11EdgeS000G036082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 3 q11EdgeS000G036082P03LogP3 q11EdgeS000G036082P03LogP4 q11EdgeS000G036082P03LogP3_exact hBridge19
theorem q11EdgeS000G036082P03LogP5_exact : (q11EdgeS000G036082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P03LogP5 := by
  have hBridge1 : q11EdgeS000G036082P03LogP5 = N3.frac (380453469729692201035075864057914116429911715592395981559754170571183126393852124932017463237314936190028665590601) (884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849) := rfl
  have hBridge2 : q11EdgeS000G036082P03LogP4 = N3.frac (7315453251835432333548592145538711490118278811392006930169124556979219909010352645595995681) (227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121) := rfl
  have hBridge3 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt4 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge8 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge10 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge9.trans hBridge8
  have hInt11 : (227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7315453251835432333548592145538711490118278811392006930169124556979219909010352645595995681 : Int) * (52006821263499592417321 : Int) * (884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849 : Int) = (380453469729692201035075864057914116429911715592395981559754170571183126393852124932017463237314936190028665590601 : Int) * 227743388448715944848435739855569315752286432315338881778731294136655649186624708803823612390809121 * 3884735411933513670934569 := rfl
  have hBridge15 : (q11EdgeS000G036082P03LogP4 * (q11EdgeS000G036082P03LogY ^ 2)) = N3.frac (380453469729692201035075864057914116429911715592395981559754170571183126393852124932017463237314936190028665590601) (884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (380453469729692201035075864057914116429911715592395981559754170571183126393852124932017463237314936190028665590601 : Int) * 884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849 = (380453469729692201035075864057914116429911715592395981559754170571183126393852124932017463237314936190028665590601 : Int) * 884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849 := rfl
  have hBridge19 : (q11EdgeS000G036082P03LogP4 * (q11EdgeS000G036082P03LogY ^ 2)) = q11EdgeS000G036082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 4 q11EdgeS000G036082P03LogP4 q11EdgeS000G036082P03LogP5 q11EdgeS000G036082P03LogP4_exact hBridge19
theorem q11EdgeS000G036082P03LogP6_exact : (q11EdgeS000G036082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P03LogP6 := by
  have hBridge1 : q11EdgeS000G036082P03LogP6 = N3.frac (19786175599310354891856672882869619983010306353451657411361002459068019598888773940810249097185510335723187433477339826607755287727199921) (3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081) := rfl
  have hBridge2 : q11EdgeS000G036082P03LogP5 = N3.frac (380453469729692201035075864057914116429911715592395981559754170571183126393852124932017463237314936190028665590601) (884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849) := rfl
  have hBridge3 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hInt4 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge8 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge10 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge9.trans hBridge8
  have hInt11 : (884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380453469729692201035075864057914116429911715592395981559754170571183126393852124932017463237314936190028665590601 : Int) * (52006821263499592417321 : Int) * (3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081 : Int) = (19786175599310354891856672882869619983010306353451657411361002459068019598888773940810249097185510335723187433477339826607755287727199921 : Int) * 884722805940456755014879685837022999600742730678636950686177300571996395246900377286215719485347921208166057422650159403849 * 3884735411933513670934569 := rfl
  have hBridge15 : (q11EdgeS000G036082P03LogP5 * (q11EdgeS000G036082P03LogY ^ 2)) = N3.frac (19786175599310354891856672882869619983010306353451657411361002459068019598888773940810249097185510335723187433477339826607755287727199921) (3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19786175599310354891856672882869619983010306353451657411361002459068019598888773940810249097185510335723187433477339826607755287727199921 : Int) * 3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081 = (19786175599310354891856672882869619983010306353451657411361002459068019598888773940810249097185510335723187433477339826607755287727199921 : Int) * 3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081 := rfl
  have hBridge19 : (q11EdgeS000G036082P03LogP5 * (q11EdgeS000G036082P03LogY ^ 2)) = q11EdgeS000G036082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03LogY ^ 2) 5 q11EdgeS000G036082P03LogP5 q11EdgeS000G036082P03LogP6 q11EdgeS000G036082P03LogP5_exact hBridge19
def q11EdgeS000G036082P03LogPositive : QI := ⟨((1268665732863 : Rat) / 1099511627776), ((317166433217 : Rat) / 274877906944)⟩
theorem q11EdgeS000G036082P03LogPositive_exact : logPos q11EdgeS000G036082P03LogArgument q11EdgeS000G036082P03LogK = q11EdgeS000G036082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082P03LogArgument q11EdgeS000G036082P03LogK q11EdgeS000G036082P03LogDown q11EdgeS000G036082P03LogUp q11EdgeS000G036082P03LogY q11EdgeS000G036082P03LogH0 q11EdgeS000G036082P03LogP6 q11EdgeS000G036082P03LogPositive
    q11EdgeS000G036082P03LogDown_exact q11EdgeS000G036082P03LogUp_exact q11EdgeS000G036082P03LogY_exact q11EdgeS000G036082P03LogH0_exact q11EdgeS000G036082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P03LogDown = N3.frac (871461586637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082P03LogUp = N3.frac (435730793319) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G036082P03LogY = N3.frac (-228050041139) (1970973214413) := rfl
  have hBridge7 : q11EdgeS000G036082P03LogH0 = N3.frac (5430962136792102710703467485772585754259954114082366716052023053784956628810996222430204609252405275137975351148294601499796) (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855) := rfl
  have hBridge8 : q11EdgeS000G036082P03LogP6 = N3.frac (19786175599310354891856672882869619983010306353451657411361002459068019598888773940810249097185510335723187433477339826607755287727199921) (3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871461586637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871461586636 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1970973214413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970973214412 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-228050041139 : Int) * 1 < (0 : Int) * 1970973214413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228050041138 rfl
  have hBridge16 : q11EdgeS000G036082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082P03LogY) = N3.frac (228050041139) (1970973214413) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-228050041139) (1970973214413))
  have hInt18 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-228050041139 : Int) * (5430962136792102710703467485772585754259954114082366716052023053784956628810996222430204609252405275137975351148294601499796 : Int) * (10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 : Int) = (-1238531138719790368666239175760387078457387880216736028830148189079835768859678441180781755696198443029915892730536554761720088900107644 : Int) * 1970973214413 * 5406639369636124613979820302337362775337872243036114698637750170162200193175502305637984952410459518494348128693973196356855 := rfl
  have hBridge22 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0) = N3.frac (-1238531138719790368666239175760387078457387880216736028830148189079835768859678441180781755696198443029915892730536554761720088900107644) (10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1238531138719790368666239175760387078457387880216736028830148189079835768859678441180781755696198443029915892730536554761720088900107644 : Int) * (10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 : Int) = (-2477062277439580737332478351520774156914775760433472057660296378159671537719356882361563511392396886059831785461073109523440177800215288 : Int) * 1 * 10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) = N3.frac (-2477062277439580737332478351520774156914775760433472057660296378159671537719356882361563511392396886059831785461073109523440177800215288) (10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6774065461799335503944485402158526352824679266604449602209938434470813568142826550483188407141737190907622490456980457871545682063529998499475435093655351595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228050041139 : Int) * (19786175599310354891856672882869619983010306353451657411361002459068019598888773940810249097185510335723187433477339826607755287727199921 : Int) * (6774065461799335503944485402158526352824679266604449602209938434470813568142826550483188407141737190907622490456980457871545682063529998499475435093655351595453 : Int) = (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019 : Int) * 1970973214413 * 3436914013982074348053463042350836390582111603112855652499156211256690398073473471404996914103914080581059573535636519310570295547539828939725756081 := rfl
  have hBridge32 : ((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) = N3.frac (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019) (6774065461799335503944485402158526352824679266604449602209938434470813568142826550483188407141737190907622490456980457871545682063529998499475435093655351595453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1970973214413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-228050041139 : Int) * (-228050041139 : Int) * (3884735411933513670934569 : Int) = (52006821263499592417321 : Int) * 1970973214413 * 1970973214413 := rfl
  have hBridge37 : (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) = N3.frac (52006821263499592417321) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082P03LogY ^ 2) = (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogY) := pow_two q11EdgeS000G036082P03LogY
  have hBridge39 : (q11EdgeS000G036082P03LogY ^ 2) = N3.frac (52006821263499592417321) (3884735411933513670934569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3884735411933513670934569 - (52006821263499592417321 : Int) * 1) * (3884735411933513670934569 : Int) = (3832728590670014078517248 : Int) * 1 * 3884735411933513670934569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2)) = N3.frac (3832728590670014078517248) (3884735411933513670934569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6774065461799335503944485402158526352824679266604449602209938434470813568142826550483188407141737190907622490456980457871545682063529998499475435093655351595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3884735411933513670934569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6683377789579286413486027677136861455768454878191769176215703895621658262571368472375016184101500641523250101232627337155977897336127169461878865995568540286976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3832728590670014078517248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019 : Int) * 3884735411933513670934569 * (6683377789579286413486027677136861455768454878191769176215703895621658262571368472375016184101500641523250101232627337155977897336127169461878865995568540286976 : Int) = (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019 : Int) * 6774065461799335503944485402158526352824679266604449602209938434470813568142826550483188407141737190907622490456980457871545682063529998499475435093655351595453 * (3832728590670014078517248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))) = N3.frac (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019) (6683377789579286413486027677136861455768454878191769176215703895621658262571368472375016184101500641523250101232627337155977897336127169461878865995568540286976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6683377789579286413486027677136861455768454878191769176215703895621658262571368472375016184101500641523250101232627337155977897336127169461878865995568540286976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3341688894789643206743013838568430727884227439095884588107851947810829131285684236187508092050750320761625050616313668577988948668063584730939432997784270143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019 : Int) * (3341688894789643206743013838568430727884227439095884588107851947810829131285684236187508092050750320761625050616313668577988948668063584730939432997784270143488 : Int) = (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019 : Int) * 1 * 6683377789579286413486027677136861455768454878191769176215703895621658262571368472375016184101500641523250101232627337155977897336127169461878865995568540286976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2)))) = N3.frac (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019) (3341688894789643206743013838568430727884227439095884588107851947810829131285684236187508092050750320761625050616313668577988948668063584730939432997784270143488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G036082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G036082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G036082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435730793319 : Int) * 1099511627776 - (871461586637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G036082P03LogUp - q11EdgeS000G036082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871461586637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871461586637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871461586637 : Int) = (1 : Int) * 1099511627776 * (871461586637 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082P03LogUp - q11EdgeS000G036082P03LogDown) / q11EdgeS000G036082P03LogDown) = N3.frac (1) (871461586637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3341688894789643206743013838568430727884227439095884588107851947810829131285684236187508092050750320761625050616313668577988948668063584730939432997784270143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2477062277439580737332478351520774156914775760433472057660296378159671537719356882361563511392396886059831785461073109523440177800215288 : Int) * 3341688894789643206743013838568430727884227439095884588107851947810829131285684236187508092050750320761625050616313668577988948668063584730939432997784270143488 - (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019 : Int) * 10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115) * (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 : Int) = (-42722583352506041698529280541056768270896542374453091879783929530240319605990773043425810802376870870749513279876653497943363926077072688159987087457969011044453 : Int) * 10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 * 3341688894789643206743013838568430727884227439095884588107851947810829131285684236187508092050750320761625050616313668577988948668063584730939432997784270143488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))))) = N3.frac (-42722583352506041698529280541056768270896542374453091879783929530240319605990773043425810802376870870749513279876653497943363926077072688159987087457969011044453) (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42722583352506041698529280541056768270896542374453091879783929530240319605990773043425810802376870870749513279876653497943363926077072688159987087457969011044453 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840) * (17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 : Int) = (20224424608040357375678686153068613968463022892101167084619741533181653609909469524279950598255500535215624675054189743058031307540100664141997927743820376882915507728824553131 : Int) * 183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))))) + ((q11EdgeS000G036082P03LogK : Rat) * L2.lo)) = N3.frac (20224424608040357375678686153068613968463022892101167084619741533181653609909469524279950598255500535215624675054189743058031307540100664141997927743820376882915507728824553131) (17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3341688894789643206743013838568430727884227439095884588107851947810829131285684236187508092050750320761625050616313668577988948668063584730939432997784270143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2477062277439580737332478351520774156914775760433472057660296378159671537719356882361563511392396886059831785461073109523440177800215288 : Int) * 3341688894789643206743013838568430727884227439095884588107851947810829131285684236187508092050750320761625050616313668577988948668063584730939432997784270143488 + (4512238159406204413116604147030082565498796844965643547308610856770742033125843175887048457605993241176382595520715173282181720182632723793327550019 : Int) * 10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115) * (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 : Int) = (-42722583352009695500994598055613941814723233292248224226837708740036372411745991419781968053029295540412854023347251412436085257016032698939897487840702980542363 : Int) * 10656341377543588600580035218013989406456976816992821342020603245151029436331529325189191974364568229729217553185011750403934520377351115 * 3341688894789643206743013838568430727884227439095884588107851947810829131285684236187508092050750320761625050616313668577988948668063584730939432997784270143488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))))) = N3.frac (-42722583352009695500994598055613941814723233292248224226837708740036372411745991419781968053029295540412854023347251412436085257016032698939897487840702980542363) (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871461586637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42722583352009695500994598055613941814723233292248224226837708740036372411745991419781968053029295540412854023347251412436085257016032698939897487840702980542363 : Int) * 871461586637 + (1 : Int) * 183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840) * (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 : Int) = (-42722583351798793618419723576670849631157365858704027874868362639517079538291892845400914564907351088888730673151729651699118142802530991679627142848801686278043 : Int) * 183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 * 871461586637 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))))) + ((q11EdgeS000G036082P03LogUp - q11EdgeS000G036082P03LogDown) / q11EdgeS000G036082P03LogDown)) = N3.frac (-42722583351798793618419723576670849631157365858704027874868362639517079538291892845400914564907351088888730673151729651699118142802530991679627142848801686278043) (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42722583351798793618419723576670849631157365858704027874868362639517079538291892845400914564907351088888730673151729651699118142802530991679627142848801686278043 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840) * (17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 : Int) = (20224424608107805808646553312226632022708104606539757266445649422454704621222978884811193678576902612684631070093796446008320512980844701772454730966729762476979584880099832149 : Int) * 183792889213430376370865761121263690033632509150273652345931857129595602220712632990312945062791267641889377783897251771789392176743497160201668814878134857891840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))))) + ((q11EdgeS000G036082P03LogUp - q11EdgeS000G036082P03LogDown) / q11EdgeS000G036082P03LogDown)) + ((q11EdgeS000G036082P03LogK : Rat) * L2.hi)) = N3.frac (20224424608107805808646553312226632022708104606539757266445649422454704621222978884811193678576902612684631070093796446008320512980844701772454730966729762476979584880099832149) (17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268665732863 : Int) * 17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 ≤ (20224424608040357375678686153068613968463022892101167084619741533181653609909469524279950598255500535215624675054189743058031307540100664141997927743820376882915507728824553131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12539507786948307284849241675904078011993818474124274922926539078257349539068234042819919381053742796576772823882341950838017040582903670457486075508043475593393208181607366656 rfl
  have hInt115 : (20224424608040357375678686153068613968463022892101167084619741533181653609909469524279950598255500535215624675054189743058031307540100664141997927743820376882915507728824553131 : Int) * 1099511627776 < ((1268665732863 : Int)+1) * 17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4988348011146478059357164070676397798403568949417142422686163971363813087266207427356104585048024518514300954641794761406912480667200962893045389533892908406606791818392633343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))))) + ((q11EdgeS000G036082P03LogK : Rat) * L2.lo))) = N3.frac (1268665732863) 1099511627776 := root129_rdn_cert (1268665732863 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268665732868 : Int)-1) * 17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 < (20224424608107805808646553312226632022708104606539757266445649422454704621222978884811193678576902612684631070093796446008320512980844701772454730966729762476979584880099832149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16588420918009208776788915114588237454911361589934400724128413658972367890450395511036934965181949135564135661498780985972451283212642803129781744417736171439324235531366170623 rfl
  have hInt119 : (20224424608107805808646553312226632022708104606539757266445649422454704621222978884811193678576902612684631070093796446008320512980844701772454730966729762476979584880099832149 : Int) * 1099511627776 ≤ (1268665732868 : Int) * 17527855798094785344206405746580475810397387423541417345612703049621162626334441470176023966101767315091073778524136712244929521250104633350531465041936384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 939434880085576567417490631992238355486025833607016621484289390648794735884045959139089000919818179526938117025355726272478238037461830220749720624200212560675764468633829376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))))) + ((q11EdgeS000G036082P03LogUp - q11EdgeS000G036082P03LogDown) / q11EdgeS000G036082P03LogDown)) + ((q11EdgeS000G036082P03LogK : Rat) * L2.hi))) = N3.frac (1268665732868) 1099511627776 := root129_rup_cert (1268665732868 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082P03LogPositive.lo = N3.frac (1268665732863) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G036082P03LogPositive.hi = N3.frac (317166433217) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268665732863 : Int) * 1099511627776 = (1268665732863 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))))) + ((q11EdgeS000G036082P03LogK : Rat) * L2.lo))) = q11EdgeS000G036082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268665732868 : Int) * 274877906944 = (317166433217 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082P03LogY * q11EdgeS000G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P03LogY) * q11EdgeS000G036082P03LogP6) / ((1 : Rat) - (q11EdgeS000G036082P03LogY ^ 2))))) + ((q11EdgeS000G036082P03LogUp - q11EdgeS000G036082P03LogDown) / q11EdgeS000G036082P03LogDown)) + ((q11EdgeS000G036082P03LogK : Rat) * L2.hi))) = q11EdgeS000G036082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082P03LogValue : QI := ⟨((1268665732863 : Rat) / 1099511627776), ((317166433217 : Rat) / 274877906944)⟩
theorem q11EdgeS000G036082P03LogValue_exact : logI q11EdgeS000G036082P03LogArgument = q11EdgeS000G036082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082P03LogArgument q11EdgeS000G036082P03LogK q11EdgeS000G036082P03LogPositive q11EdgeS000G036082P03LogValue q11EdgeS000G036082P03LogK_exact q11EdgeS000G036082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P03LogArgument = N3.frac (7938331826579383677792043010876005499361) (2503922227411569385599902796275626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503922227411569385599902796275626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503922227411569385599902796275626562499 rfl
  have hInt7 : (0 : Int) * 2503922227411569385599902796275626562500 < (7938331826579383677792043010876005499361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7938331826579383677792043010876005499360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P03LogPositive.lo = N3.frac (1268665732863) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G036082P03LogPositive.hi = N3.frac (317166433217) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G036082P03LogValue.lo = N3.frac (1268665732863) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G036082P03LogValue.hi = N3.frac (317166433217) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268665732863 : Int) * 1099511627776 = (1268665732863 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G036082P03LogPositive.lo = q11EdgeS000G036082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317166433217 : Int) * 274877906944 = (317166433217 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G036082P03LogPositive.hi = q11EdgeS000G036082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082P03AtanMagnitude : Rat := ((29679868936444695173 : Rat) / 1068760747500000000)
def q11EdgeS000G036082P03AtanReduced : Rat := ((1068760747500000000 : Rat) / 29679868936444695173)
def q11EdgeS000G036082P03AtanRatio : Rat := ((1068760747500000000 : Rat) / 29679868936444695173)
def q11EdgeS000G036082P03AtanDown : Rat := ((4949124235 : Rat) / 137438953472)
def q11EdgeS000G036082P03AtanUp : Rat := ((39592993881 : Rat) / 1099511627776)
def q11EdgeS000G036082P03AtanIndex : Nat := 0
theorem q11EdgeS000G036082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082P03AtanArgument = q11EdgeS000G036082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082P03AtanArgument = N3.frac (29679868936444695173) (1068760747500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1068760747500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1068760747499999999 rfl
  have hInt5 : (0 : Int) * 1068760747500000000 ≤ (29679868936444695173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29679868936444695173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082P03AtanMagnitude = N3.frac (29679868936444695173) (1068760747500000000) := rfl
  have hInt8 : (1068760747500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1068760747500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29679868936444695173 : Int) * 1068760747500000000 = (29679868936444695173 : Int) * 1068760747500000000 := rfl
  have hBridge11 : q11EdgeS000G036082P03AtanArgument = q11EdgeS000G036082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082P03AtanMagnitude = q11EdgeS000G036082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G036082P03AtanMagnitude = N3.frac (29679868936444695173) (1068760747500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1068760747500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1068760747499999999 rfl
  have hInt5 : (1 : Int) * 1068760747500000000 < (29679868936444695173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28611108188944695172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1068760747500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1068760747500000000 * (29679868936444695173 : Int) = (1068760747500000000 : Int) * 1 * (29679868936444695173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082P03AtanMagnitude) = N3.frac (1068760747500000000) (29679868936444695173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082P03AtanReduced = N3.frac (1068760747500000000) (29679868936444695173) := rfl
  have hInt14 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1068760747500000000 : Int) * 29679868936444695173 = (1068760747500000000 : Int) * 29679868936444695173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082P03AtanMagnitude) = q11EdgeS000G036082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082P03AtanIndex_exact : atIdx q11EdgeS000G036082P03AtanReduced = q11EdgeS000G036082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G036082P03AtanReduced = N3.frac (1068760747500000000) (29679868936444695173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29679868936444695173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29679868936444695172 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1068760747500000000 : Int) * 8 < (1 : Int) * 29679868936444695173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21129782956444695172 rfl
  have hBridge13 : q11EdgeS000G036082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082P03AtanIndex]
theorem q11EdgeS000G036082P03AtanRatio_exact : (q11EdgeS000G036082P03AtanReduced - (q11EdgeS000G036082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082P03AtanReduced * ((q11EdgeS000G036082P03AtanIndex : Rat) / 4)) = q11EdgeS000G036082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G036082P03AtanReduced = N3.frac (1068760747500000000) (29679868936444695173) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1068760747500000000 : Int) * 1 - (0 : Int) * 29679868936444695173) * (29679868936444695173 : Int) = (1068760747500000000 : Int) * 29679868936444695173 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082P03AtanReduced - ((q11EdgeS000G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1068760747500000000) (29679868936444695173) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1068760747500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29679868936444695173 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082P03AtanReduced * ((q11EdgeS000G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082P03AtanReduced * ((q11EdgeS000G036082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1068760747500000000 : Int) * 1 * (29679868936444695173 : Int) = (1068760747500000000 : Int) * 29679868936444695173 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P03AtanReduced - ((q11EdgeS000G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P03AtanReduced * ((q11EdgeS000G036082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1068760747500000000) (29679868936444695173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082P03AtanRatio = N3.frac (1068760747500000000) (29679868936444695173) := rfl
  have hInt35 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29679868936444695173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1068760747500000000 : Int) * 29679868936444695173 = (1068760747500000000 : Int) * 29679868936444695173 := rfl
  have hBridge38 : ((q11EdgeS000G036082P03AtanReduced - ((q11EdgeS000G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P03AtanReduced * ((q11EdgeS000G036082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082P03AtanDown_exact : rdn q11EdgeS000G036082P03AtanRatio = q11EdgeS000G036082P03AtanDown := by
  have hBridge1 : q11EdgeS000G036082P03AtanRatio = N3.frac (1068760747500000000) (29679868936444695173) := rfl
  have hInt2 : 0 < (29679868936444695173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39592993880 : Int) * 29679868936444695173 ≤ (1068760747500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26962597616945458760 rfl
  have hInt4 : (1068760747500000000 : Int) * 1099511627776 < ((39592993880 : Int)+1) * 29679868936444695173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2717271319499236412 rfl
  have hBridge5 : (rdn q11EdgeS000G036082P03AtanRatio) = N3.frac (39592993880) 1099511627776 := root129_rdn_cert (39592993880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39592993880 : Int) * 137438953472 = (4949124235 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082P03AtanRatio) = q11EdgeS000G036082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082P03AtanUp_exact : rup q11EdgeS000G036082P03AtanRatio = q11EdgeS000G036082P03AtanUp := by
  have hBridge1 : q11EdgeS000G036082P03AtanRatio = N3.frac (1068760747500000000) (29679868936444695173) := rfl
  have hInt2 : 0 < (29679868936444695173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39592993881 : Int)-1) * 29679868936444695173 < (1068760747500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26962597616945458759 rfl
  have hInt4 : (1068760747500000000 : Int) * 1099511627776 ≤ (39592993881 : Int) * 29679868936444695173 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2717271319499236413 rfl
  have hBridge5 : (rup q11EdgeS000G036082P03AtanRatio) = N3.frac (39592993881) 1099511627776 := root129_rup_cert (39592993881 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P03AtanUp = N3.frac (39592993881) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39592993881 : Int) * 1099511627776 = (39592993881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082P03AtanRatio) = q11EdgeS000G036082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082P03AtanH0 : Rat := ((151443743058828013576351469261744038310332471460390875407432817653948353575913014277631832265483803615778844634987 : Rat) / (63 * 2 ^ 370))
def q11EdgeS000G036082P03AtanH1 : Rat := ((2671531533651690333374112770392962480054052246365939036172116232354892661914790419764761341 : Rat) / (63 * 2 ^ 296))
def q11EdgeS000G036082P03AtanH2 : Rat := ((424226270143439627698459220338275461262942922171604501551611490467527 : Rat) / (315 * 2 ^ 222))
def q11EdgeS000G036082P03AtanH3 : Rat := ((3208072016989841314872694203410066049121273229 : Rat) / (63 * 2 ^ 148))
def q11EdgeS000G036082P03AtanH4 : Rat := ((18869425524547564580509 : Rat) / (9 * 2 ^ 74))
def q11EdgeS000G036082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P03AtanP1 : Rat := ((24493830693464335225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G036082P03AtanP2 : Rat := ((599947742040095557021107729051175800625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G036082P03AtanP3 : Rat := ((14695018418456315861004969872184113980205690335022764515625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G036082P03AtanP4 : Rat := ((359937293179009041799699310458834349367091364187658497114520023819609750390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G036082P03AtanP5 : Rat := ((8816243119390482775372161057388630483784595281126007684611515845876680905427243217312949697265625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G036082P03AtanP6 : Rat := ((215943566318770362687995344687566028636277346345557149527286993638575921502207054145070758981690556191921640869140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G036082P03AtanH6_exact : hsum (-q11EdgeS000G036082P03AtanDown ^ 2) 6 0 = q11EdgeS000G036082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge8 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (-24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082P03AtanH5_exact : hsum (-q11EdgeS000G036082P03AtanDown ^ 2) 5 1 = q11EdgeS000G036082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge8 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (-24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-24493830693464335225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH6)) = q11EdgeS000G036082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P03AtanDown ^ 2) 5 0 q11EdgeS000G036082P03AtanH6 q11EdgeS000G036082P03AtanH5 q11EdgeS000G036082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ede0f3ce430de14 : q11EdgeS000G036082P03AtanH4 = N3.frac (18869425524547564580509) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanH4_exact : hsum (-q11EdgeS000G036082P03AtanDown ^ 2) 4 2 = q11EdgeS000G036082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge8 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (-24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P03AtanH4 = N3.frac (18869425524547564580509) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9ede0f3ce430de14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-24493830693464335225 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-2226711881224030475 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH5) = N3.frac (-2226711881224030475) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-2226711881224030475 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18869425524547564580509 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH5)) = N3.frac (18869425524547564580509) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18869425524547564580509 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18869425524547564580509 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH5)) = q11EdgeS000G036082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P03AtanDown ^ 2) 4 1 q11EdgeS000G036082P03AtanH5 q11EdgeS000G036082P03AtanH4 q11EdgeS000G036082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe8f5bd4330bc995 : q11EdgeS000G036082P03AtanH3 = N3.frac (3208072016989841314872694203410066049121273229) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanH3_exact : hsum (-q11EdgeS000G036082P03AtanDown ^ 2) 3 3 = q11EdgeS000G036082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge8 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (-24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P03AtanH3 = N3.frac (3208072016989841314872694203410066049121273229) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fe8f5bd4330bc995
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P03AtanH4 = N3.frac (18869425524547564580509) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9ede0f3ce430de14
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-24493830693464335225 : Int) * (18869425524547564580509 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-462184514081202501207032550185429677129525 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH4) = N3.frac (-462184514081202501207032550185429677129525) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-462184514081202501207032550185429677129525 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3208072016989841314872694203410066049121273229 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH4)) = N3.frac (3208072016989841314872694203410066049121273229) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3208072016989841314872694203410066049121273229 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3208072016989841314872694203410066049121273229 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH4)) = q11EdgeS000G036082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P03AtanDown ^ 2) 3 2 q11EdgeS000G036082P03AtanH4 q11EdgeS000G036082P03AtanH3 q11EdgeS000G036082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e2f03262f766a113 : q11EdgeS000G036082P03AtanH2 = N3.frac (424226270143439627698459220338275461262942922171604501551611490467527) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanH2_exact : hsum (-q11EdgeS000G036082P03AtanDown ^ 2) 2 4 = q11EdgeS000G036082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge8 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (-24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P03AtanH2 = N3.frac (424226270143439627698459220338275461262942922171604501551611490467527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e2f03262f766a113
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P03AtanH3 = N3.frac (3208072016989841314872694203410066049121273229) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fe8f5bd4330bc995
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-24493830693464335225 : Int) * (3208072016989841314872694203410066049121273229 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-78577972836589813509253456456744369368420496681903005154074191525 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH3) = N3.frac (-78577972836589813509253456456744369368420496681903005154074191525) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-78577972836589813509253456456744369368420496681903005154074191525 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (424226270143439627698459220338275461262942922171604501551611490467527 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH3)) = N3.frac (424226270143439627698459220338275461262942922171604501551611490467527) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (424226270143439627698459220338275461262942922171604501551611490467527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (424226270143439627698459220338275461262942922171604501551611490467527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH3)) = q11EdgeS000G036082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P03AtanDown ^ 2) 2 3 q11EdgeS000G036082P03AtanH3 q11EdgeS000G036082P03AtanH2 q11EdgeS000G036082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f1198ef819363e9 : q11EdgeS000G036082P03AtanH1 = N3.frac (2671531533651690333374112770392962480054052246365939036172116232354892661914790419764761341) (((63 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanH1_exact : hsum (-q11EdgeS000G036082P03AtanDown ^ 2) 1 5 = q11EdgeS000G036082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge8 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (-24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P03AtanH1 = N3.frac (2671531533651690333374112770392962480054052246365939036172116232354892661914790419764761341) (((63 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5f1198ef819363e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P03AtanH2 = N3.frac (424226270143439627698459220338275461262942922171604501551611490467527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e2f03262f766a113
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-24493830693464335225 : Int) * (424226270143439627698459220338275461262942922171604501551611490467527 : Int) * (((63 * 2 ^ 296 : Nat) : Int) : Int) = (-2078185287322654853222195644346356326000020320602292787818107422732794024589007100947715 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH2) = N3.frac (-2078185287322654853222195644346356326000020320602292787818107422732794024589007100947715) (((63 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 296 : Nat) : Int) + (-2078185287322654853222195644346356326000020320602292787818107422732794024589007100947715 : Int) * 3) * (((63 * 2 ^ 296 : Nat) : Int) : Int) = (2671531533651690333374112770392962480054052246365939036172116232354892661914790419764761341 : Int) * 3 * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH2)) = N3.frac (2671531533651690333374112770392962480054052246365939036172116232354892661914790419764761341) (((63 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (2671531533651690333374112770392962480054052246365939036172116232354892661914790419764761341 : Int) * ((63 * 2 ^ 296 : Nat) : Int) = (2671531533651690333374112770392962480054052246365939036172116232354892661914790419764761341 : Int) * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH2)) = q11EdgeS000G036082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P03AtanDown ^ 2) 1 4 q11EdgeS000G036082P03AtanH2 q11EdgeS000G036082P03AtanH1 q11EdgeS000G036082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_30544399186a2674 : q11EdgeS000G036082P03AtanH0 = N3.frac (151443743058828013576351469261744038310332471460390875407432817653948353575913014277631832265483803615778844634987) (((63 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanH0_exact : hsum (-q11EdgeS000G036082P03AtanDown ^ 2) 0 6 = q11EdgeS000G036082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge8 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (-24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P03AtanH0 = N3.frac (151443743058828013576351469261744038310332471460390875407432817653948353575913014277631832265483803615778844634987) (((63 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_30544399186a2674
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P03AtanH1 = N3.frac (2671531533651690333374112770392962480054052246365939036172116232354892661914790419764761341) (((63 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5f1198ef819363e9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-24493830693464335225 : Int) * (2671531533651690333374112770392962480054052246365939036172116232354892661914790419764761341 : Int) * (((63 * 2 ^ 370 : Nat) : Int) : Int) = (-65436041077515621254702998329671999727561134782656091635937501537515052280605627098317518314394954217344536725 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH1) = N3.frac (-65436041077515621254702998329671999727561134782656091635937501537515052280605627098317518314394954217344536725) (((63 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 370 : Nat) : Int) + (-65436041077515621254702998329671999727561134782656091635937501537515052280605627098317518314394954217344536725 : Int) * 1) * (((63 * 2 ^ 370 : Nat) : Int) : Int) = (151443743058828013576351469261744038310332471460390875407432817653948353575913014277631832265483803615778844634987 : Int) * 1 * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH1)) = N3.frac (151443743058828013576351469261744038310332471460390875407432817653948353575913014277631832265483803615778844634987) (((63 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (151443743058828013576351469261744038310332471460390875407432817653948353575913014277631832265483803615778844634987 : Int) * ((63 * 2 ^ 370 : Nat) : Int) = (151443743058828013576351469261744038310332471460390875407432817653948353575913014277631832265483803615778844634987 : Int) * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P03AtanDown ^ 2)) * q11EdgeS000G036082P03AtanH1)) = q11EdgeS000G036082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P03AtanDown ^ 2) 0 5 q11EdgeS000G036082P03AtanH1 q11EdgeS000G036082P03AtanH0 q11EdgeS000G036082P03AtanH1_exact hBridge33
theorem q11EdgeS000G036082P03AtanP0_exact : (q11EdgeS000G036082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1af8a8c38ca01b52 : q11EdgeS000G036082P03AtanP1 = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanP1_exact : (q11EdgeS000G036082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G036082P03AtanP1 = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1af8a8c38ca01b52
  have hBridge2 : q11EdgeS000G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge10 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24493830693464335225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P03AtanP0 * (q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24493830693464335225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (24493830693464335225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P03AtanP0 * (q11EdgeS000G036082P03AtanDown ^ 2)) = q11EdgeS000G036082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03AtanDown ^ 2) 0 q11EdgeS000G036082P03AtanP0 q11EdgeS000G036082P03AtanP1 q11EdgeS000G036082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f777b27ca8994582 : q11EdgeS000G036082P03AtanP2 = N3.frac (599947742040095557021107729051175800625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanP2_exact : (q11EdgeS000G036082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G036082P03AtanP2 = N3.frac (599947742040095557021107729051175800625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f777b27ca8994582
  have hBridge2 : q11EdgeS000G036082P03AtanP1 = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1af8a8c38ca01b52
  have hBridge3 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge10 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24493830693464335225 : Int) * (24493830693464335225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (599947742040095557021107729051175800625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P03AtanP1 * (q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (599947742040095557021107729051175800625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (599947742040095557021107729051175800625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (599947742040095557021107729051175800625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P03AtanP1 * (q11EdgeS000G036082P03AtanDown ^ 2)) = q11EdgeS000G036082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03AtanDown ^ 2) 1 q11EdgeS000G036082P03AtanP1 q11EdgeS000G036082P03AtanP2 q11EdgeS000G036082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab8c78c037e71d7c : q11EdgeS000G036082P03AtanP3 = N3.frac (14695018418456315861004969872184113980205690335022764515625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanP3_exact : (q11EdgeS000G036082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G036082P03AtanP3 = N3.frac (14695018418456315861004969872184113980205690335022764515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ab8c78c037e71d7c
  have hBridge2 : q11EdgeS000G036082P03AtanP2 = N3.frac (599947742040095557021107729051175800625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f777b27ca8994582
  have hBridge3 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge10 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (599947742040095557021107729051175800625 : Int) * (24493830693464335225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (14695018418456315861004969872184113980205690335022764515625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P03AtanP2 * (q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (14695018418456315861004969872184113980205690335022764515625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14695018418456315861004969872184113980205690335022764515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (14695018418456315861004969872184113980205690335022764515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P03AtanP2 * (q11EdgeS000G036082P03AtanDown ^ 2)) = q11EdgeS000G036082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03AtanDown ^ 2) 2 q11EdgeS000G036082P03AtanP2 q11EdgeS000G036082P03AtanP3 q11EdgeS000G036082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b3d1fb5cf94a5d42 : q11EdgeS000G036082P03AtanP4 = N3.frac (359937293179009041799699310458834349367091364187658497114520023819609750390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanP4_exact : (q11EdgeS000G036082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G036082P03AtanP4 = N3.frac (359937293179009041799699310458834349367091364187658497114520023819609750390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b3d1fb5cf94a5d42
  have hBridge2 : q11EdgeS000G036082P03AtanP3 = N3.frac (14695018418456315861004969872184113980205690335022764515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ab8c78c037e71d7c
  have hBridge3 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge10 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14695018418456315861004969872184113980205690335022764515625 : Int) * (24493830693464335225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (359937293179009041799699310458834349367091364187658497114520023819609750390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P03AtanP3 * (q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (359937293179009041799699310458834349367091364187658497114520023819609750390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359937293179009041799699310458834349367091364187658497114520023819609750390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (359937293179009041799699310458834349367091364187658497114520023819609750390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P03AtanP3 * (q11EdgeS000G036082P03AtanDown ^ 2)) = q11EdgeS000G036082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03AtanDown ^ 2) 3 q11EdgeS000G036082P03AtanP3 q11EdgeS000G036082P03AtanP4 q11EdgeS000G036082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b945e3d3a69de3d6 : q11EdgeS000G036082P03AtanP5 = N3.frac (8816243119390482775372161057388630483784595281126007684611515845876680905427243217312949697265625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanP5_exact : (q11EdgeS000G036082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G036082P03AtanP5 = N3.frac (8816243119390482775372161057388630483784595281126007684611515845876680905427243217312949697265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b945e3d3a69de3d6
  have hBridge2 : q11EdgeS000G036082P03AtanP4 = N3.frac (359937293179009041799699310458834349367091364187658497114520023819609750390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b3d1fb5cf94a5d42
  have hBridge3 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge10 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (359937293179009041799699310458834349367091364187658497114520023819609750390625 : Int) * (24493830693464335225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (8816243119390482775372161057388630483784595281126007684611515845876680905427243217312949697265625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P03AtanP4 * (q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (8816243119390482775372161057388630483784595281126007684611515845876680905427243217312949697265625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8816243119390482775372161057388630483784595281126007684611515845876680905427243217312949697265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (8816243119390482775372161057388630483784595281126007684611515845876680905427243217312949697265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P03AtanP4 * (q11EdgeS000G036082P03AtanDown ^ 2)) = q11EdgeS000G036082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03AtanDown ^ 2) 4 q11EdgeS000G036082P03AtanP4 q11EdgeS000G036082P03AtanP5 q11EdgeS000G036082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_694c1198e20b00c3 : q11EdgeS000G036082P03AtanP6 = N3.frac (215943566318770362687995344687566028636277346345557149527286993638575921502207054145070758981690556191921640869140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanP6_exact : (q11EdgeS000G036082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G036082P03AtanP6 = N3.frac (215943566318770362687995344687566028636277346345557149527286993638575921502207054145070758981690556191921640869140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_694c1198e20b00c3
  have hBridge2 : q11EdgeS000G036082P03AtanP5 = N3.frac (8816243119390482775372161057388630483784595281126007684611515845876680905427243217312949697265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b945e3d3a69de3d6
  have hBridge3 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4949124235 : Int) * (4949124235 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24493830693464335225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P03AtanDown ^ 2) = (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanDown) := pow_two q11EdgeS000G036082P03AtanDown
  have hBridge10 : (q11EdgeS000G036082P03AtanDown ^ 2) = N3.frac (24493830693464335225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8816243119390482775372161057388630483784595281126007684611515845876680905427243217312949697265625 : Int) * (24493830693464335225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (215943566318770362687995344687566028636277346345557149527286993638575921502207054145070758981690556191921640869140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P03AtanP5 * (q11EdgeS000G036082P03AtanDown ^ 2)) = N3.frac (215943566318770362687995344687566028636277346345557149527286993638575921502207054145070758981690556191921640869140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215943566318770362687995344687566028636277346345557149527286993638575921502207054145070758981690556191921640869140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (215943566318770362687995344687566028636277346345557149527286993638575921502207054145070758981690556191921640869140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P03AtanP5 * (q11EdgeS000G036082P03AtanDown ^ 2)) = q11EdgeS000G036082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P03AtanDown ^ 2) 5 q11EdgeS000G036082P03AtanP5 q11EdgeS000G036082P03AtanP6 q11EdgeS000G036082P03AtanP5_exact hBridge19
def q11EdgeS000G036082P03AtanSeries : QI := ⟨((184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Rat) / (819 * 2 ^ 481)), ((184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Rat) / (819 * 2 ^ 481))⟩
def q11EdgeS000G036082P03AtanShifted : QI := ⟨((184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Rat) / (819 * 2 ^ 481)), ((184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Rat) / (819 * 2 ^ 481))⟩
def q11EdgeS000G036082P03AtanPositive : QI := ⟨((748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899 : Rat) / (78105926513671875 * 2 ^ 481)), ((748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493 : Rat) / (78105926513671875 * 2 ^ 481))⟩
def q11EdgeS000G036082P03AtanValue : QI := ⟨((1687532932309 : Rat) / 1099511627776), ((1687532932311 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6313c30e987a601d : q11EdgeS000G036082P03AtanSeries.lo = N3.frac (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03986c1038cccefe : q11EdgeS000G036082P03AtanSeries.hi = N3.frac (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanSeries_exact : atser q11EdgeS000G036082P03AtanRatio = q11EdgeS000G036082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082P03AtanRatio q11EdgeS000G036082P03AtanDown q11EdgeS000G036082P03AtanUp q11EdgeS000G036082P03AtanH0 q11EdgeS000G036082P03AtanP6 q11EdgeS000G036082P03AtanSeries
    q11EdgeS000G036082P03AtanDown_exact q11EdgeS000G036082P03AtanUp_exact q11EdgeS000G036082P03AtanH0_exact q11EdgeS000G036082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P03AtanDown = N3.frac (4949124235) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G036082P03AtanUp = N3.frac (39592993881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P03AtanH0 = N3.frac (151443743058828013576351469261744038310332471460390875407432817653948353575913014277631832265483803615778844634987) (((63 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_30544399186a2674
  have hBridge7 : q11EdgeS000G036082P03AtanP6 = N3.frac (215943566318770362687995344687566028636277346345557149527286993638575921502207054145070758981690556191921640869140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_694c1198e20b00c3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4949124235 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4949124235 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (4949124235 : Int) * (151443743058828013576351469261744038310332471460390875407432817653948353575913014277631832265483803615778844634987 : Int) * (((63 * 2 ^ 407 : Nat) : Int) : Int) = (749513899011558752687630079401154978368434885412066324051791256985491640120900011213328719472560846474831708383313890609945 : Int) * 137438953472 * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanH0) = N3.frac (749513899011558752687630079401154978368434885412066324051791256985491640120900011213328719472560846474831708383313890609945) (((63 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4949124235 : Int) * (215943566318770362687995344687566028636277346345557149527286993638575921502207054145070758981690556191921640869140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1068731537460556137378897503960411535486504214980285573303014854016966923994030537657326899066128652920068704046430330810546875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanP6) = N3.frac (1068731537460556137378897503960411535486504214980285573303014854016966923994030537657326899066128652920068704046430330810546875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1068731537460556137378897503960411535486504214980285573303014854016966923994030537657326899066128652920068704046430330810546875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1068731537460556137378897503960411535486504214980285573303014854016966923994030537657326899066128652920068704046430330810546875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanP6) / (13 : Rat)) = N3.frac (1068731537460556137378897503960411535486504214980285573303014854016966923994030537657326899066128652920068704046430330810546875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((749513899011558752687630079401154978368434885412066324051791256985491640120900011213328719472560846474831708383313890609945 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1068731537460556137378897503960411535486504214980285573303014854016966923994030537657326899066128652920068704046430330810546875 : Int) * ((63 * 2 ^ 407 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Int) * ((63 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanH0) - ((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanP6) / (13 : Rat))) = N3.frac (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((749513899011558752687630079401154978368434885412066324051791256985491640120900011213328719472560846474831708383313890609945 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1068731537460556137378897503960411535486504214980285573303014854016966923994030537657326899066128652920068704046430330810546875 : Int) * ((63 * 2 ^ 407 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (184052924387130716342600772496988557841770177313683924916884857626943713358335538283203000540282561622961715801224740044015581835993391781070402565 : Int) * ((63 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanH0) + ((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanP6) / (13 : Rat))) = N3.frac (184052924387130716342600772496988557841770177313683924916884857626943713358335538283203000540282561622961715801224740044015581835993391781070402565) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39592993881 : Int) * 137438953472 - (4949124235 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G036082P03AtanUp - q11EdgeS000G036082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((184052924387130716342600772496988557841770177313683924916884857626943713358335538283203000540282561622961715801224740044015581835993391781070402565 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 481 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Int) * ((819 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanH0) + ((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P03AtanUp - q11EdgeS000G036082P03AtanDown)) = N3.frac (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082P03AtanSeries.lo = N3.frac (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6313c30e987a601d
  have hBridge52 : q11EdgeS000G036082P03AtanSeries.hi = N3.frac (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03986c1038cccefe
  have hInt53 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanH0) - ((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanP6) / (13 : Rat))) = q11EdgeS000G036082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanH0) + ((q11EdgeS000G036082P03AtanDown * q11EdgeS000G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P03AtanUp - q11EdgeS000G036082P03AtanDown)) = q11EdgeS000G036082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_28a19ad75ac13bac : q11EdgeS000G036082P03AtanShifted.lo = N3.frac (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f28a9b35d7fdf443 : q11EdgeS000G036082P03AtanShifted.hi = N3.frac (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanShifted_exact : atanS q11EdgeS000G036082P03AtanReduced = q11EdgeS000G036082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082P03AtanReduced q11EdgeS000G036082P03AtanRatio q11EdgeS000G036082P03AtanIndex q11EdgeS000G036082P03AtanSeries q11EdgeS000G036082P03AtanShifted
    q11EdgeS000G036082P03AtanIndex_exact q11EdgeS000G036082P03AtanRatio_exact q11EdgeS000G036082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P03AtanSeries.lo = N3.frac (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6313c30e987a601d
  have hBridge5 : q11EdgeS000G036082P03AtanSeries.hi = N3.frac (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03986c1038cccefe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 481 : Nat) : Int) + (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Int) * 1) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Int) * 1 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082P03AtanSeries.lo) = N3.frac (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 481 : Nat) : Int) + (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Int) * 1) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Int) * 1 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082P03AtanSeries.hi) = N3.frac (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082P03AtanShifted.lo = N3.frac (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_28a19ad75ac13bac
  have hBridge17 : q11EdgeS000G036082P03AtanShifted.hi = N3.frac (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f28a9b35d7fdf443
  have hInt18 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082P03AtanSeries.lo) = q11EdgeS000G036082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082P03AtanSeries.hi) = q11EdgeS000G036082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_07e6b61d3e50d3c9 : q11EdgeS000G036082P03AtanPositive.lo = N3.frac (748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c5739aaee0d05d1 : q11EdgeS000G036082P03AtanPositive.hi = N3.frac (748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P03AtanPositive_exact : atanP q11EdgeS000G036082P03AtanMagnitude = q11EdgeS000G036082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082P03AtanMagnitude q11EdgeS000G036082P03AtanReduced q11EdgeS000G036082P03AtanShifted q11EdgeS000G036082P03AtanPositive
    q11EdgeS000G036082P03AtanReduced_exact q11EdgeS000G036082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P03AtanMagnitude = N3.frac (29679868936444695173) (1068760747500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1068760747500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1068760747499999999 rfl
  have hInt7 : (1 : Int) * 1068760747500000000 < (29679868936444695173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28611108188944695172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082P03AtanShifted.lo = N3.frac (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_28a19ad75ac13bac
  have hBridge24 : q11EdgeS000G036082P03AtanShifted.hi = N3.frac (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f28a9b35d7fdf443
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 481 : Nat) : Int) - (184052924391781348492585944710737746893803581326462302060657619278276060804655409978241070065314987174013062365242431490855675583864992083678491653 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899 : Int) * 100000000000000000000 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P03AtanShifted.hi) = N3.frac (748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 481 : Nat) : Int) - (184052924387130716207940598776958484532029091814672071445585326539427731122155666677065168117034713878138526518892529776086925126143170098941496315 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493 : Int) * 200000000000000000000 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P03AtanShifted.lo) = N3.frac (748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082P03AtanPositive.lo = N3.frac (748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07e6b61d3e50d3c9
  have hBridge46 : q11EdgeS000G036082P03AtanPositive.hi = N3.frac (748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c5739aaee0d05d1
  have hInt47 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P03AtanShifted.hi) = q11EdgeS000G036082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P03AtanShifted.lo) = q11EdgeS000G036082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082P03AtanValue_exact : atanI q11EdgeS000G036082P03AtanArgument = q11EdgeS000G036082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082P03AtanArgument q11EdgeS000G036082P03AtanMagnitude q11EdgeS000G036082P03AtanPositive q11EdgeS000G036082P03AtanValue
    q11EdgeS000G036082P03AtanMagnitude_exact q11EdgeS000G036082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P03AtanArgument = N3.frac (29679868936444695173) (1068760747500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1068760747500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1068760747499999999 rfl
  have hInt7 : (0 : Int) * 1068760747500000000 ≤ (29679868936444695173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29679868936444695173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P03AtanPositive.lo = N3.frac (748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07e6b61d3e50d3c9
  have hBridge10 : q11EdgeS000G036082P03AtanPositive.hi = N3.frac (748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c5739aaee0d05d1
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1687532932309 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) ≤ (748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 377206182481498152421610355662251797841123500255517647581335146825091097715719494876673380904744359459298043745302118425457315458017927292598696126724353896218624 rfl
  have hInt13 : (748452654758318336031030699453041149992231562304905842196686551398296325803060019325358789498722832236919452326812721295510499510515508553973691870814634872773899 : Int) * 1099511627776 < ((1687532932309 : Int)+1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110447943248787041498816610280246066769186458935349084549411608762139480533904384151366684557177318011843438910877695751363800432740035061270103873275646103781375 rfl
  have hBridge14 : (rdn q11EdgeS000G036082P03AtanPositive.lo) = N3.frac (1687532932309) 1099511627776 := root129_rdn_cert (1687532932309 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1687532932311 : Int)-1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) < (748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 377206199282547692153975962286561006364112532473085194252921068340361233114211451236055361041714617565291519842234226544719618670566860403678833037400417991917567 rfl
  have hInt17 : (748452654758761854889960568776854325073178462751205992367885712119815266099999510482938945490202148349882160116275755063074103200053142662159528115284599000949493 : Int) * 1099511627776 ≤ (1687532932311 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 110447926447737501766451003655936858246197426717781537877825687246869345135412427791984704420207059905849962813945587632101497220191101950189966962599582008082432 rfl
  have hBridge18 : (rup q11EdgeS000G036082P03AtanPositive.hi) = N3.frac (1687532932311) 1099511627776 := root129_rup_cert (1687532932311 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082P03AtanValue.lo = N3.frac (1687532932309) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082P03AtanValue.hi = N3.frac (1687532932311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687532932309 : Int) * 1099511627776 = (1687532932309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082P03AtanPositive.lo) = q11EdgeS000G036082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687532932311 : Int) * 1099511627776 = (1687532932311 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082P03AtanPositive.hi) = q11EdgeS000G036082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082P03 : EV := ⟨⟨((-719608270411 : Rat) / 1099511627776), ((-719608270405 : Rat) / 1099511627776)⟩, ⟨((1268665732863 : Rat) / 2199023255552), ((317166433217 : Rat) / 549755813888)⟩, ⟨((1687532932309 : Rat) / 1099511627776), ((1687532932311 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082P03AtU_exact : edge q11EdgeS000G036082P03U q11EdgeS000G036082Y = q11EdgeS000G036082P03 := by
  refine q11Edge082_exact q11EdgeS000G036082P03U q11EdgeS000G036082Y q11EdgeS000G036082P03LogArgument q11EdgeS000G036082P03AtanArgument q11EdgeS000G036082P03LogValue q11EdgeS000G036082P03AtanValue q11EdgeS000G036082P03
    q11EdgeS000G036082P03LogArgument_exact q11EdgeS000G036082P03AtanArgument_exact q11EdgeS000G036082P03LogValue_exact q11EdgeS000G036082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P03U = N3.frac (89039606809334085519) (50039206902303811250) := rfl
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
  have hInt17 : 0 < (50039206902303811250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50039206902303811249 rfl
  have hInt18 : (0 : Int) * 50039206902303811250 ≤ (89039606809334085519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89039606809334085519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082P03LogValue.lo = N3.frac (1268665732863) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G036082P03LogValue.hi = N3.frac (317166433217) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268665732863 : Int) * (2199023255552 : Int) = (1268665732863 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.lo) = N3.frac (1268665732863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317166433217 : Int) * (549755813888 : Int) = (317166433217 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.hi) = N3.frac (317166433217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082P03AtanValue.lo = N3.frac (1687532932309) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082P03AtanValue.hi = N3.frac (1687532932311) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268665732863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930357522689 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930357522689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50039206902303811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89039606809334085519 : Int) * (-930357522689 : Int) * (110037379667544236223952322560000 : Int) = (-82838668012334675365224108840591 : Int) * 50039206902303811250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.lo) - (1 : Rat))) = N3.frac (-82838668012334675365224108840591) (110037379667544236223952322560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1687532932309 : Int) * (343866811461075738199851008 : Int) = (33816917965601882643328125 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082P03AtanValue.lo) = N3.frac (33816917965601882643328125) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82838668012334675365224108840591 : Int) * 343866811461075738199851008 + (33816917965601882643328125 : Int) * 110037379667544236223952322560000) * (110037379667544236223952322560000 : Int) = (-72017254263342072919359108840591 : Int) * 110037379667544236223952322560000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P03AtanValue.lo)) = N3.frac (-72017254263342072919359108840591) (110037379667544236223952322560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317166433217 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232589380671 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.hi) - (1 : Rat)) = N3.frac (-232589380671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50039206902303811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27509344916886059055988080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89039606809334085519 : Int) * (-232589380671 : Int) * (27509344916886059055988080640000 : Int) = (-20709667002972369332794359603249 : Int) * 50039206902303811250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.hi) - (1 : Rat))) = N3.frac (-20709667002972369332794359603249) (27509344916886059055988080640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1687532932311 : Int) * (343866811461075738199851008 : Int) = (33816917965641961171359375 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082P03AtanValue.hi) = N3.frac (33816917965641961171359375) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27509344916886059055988080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27509344916886059055988080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20709667002972369332794359603249 : Int) * 343866811461075738199851008 + (33816917965641961171359375 : Int) * 27509344916886059055988080640000) * (27509344916886059055988080640000 : Int) = (-18004313565721012439085609603249 : Int) * 27509344916886059055988080640000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P03AtanValue.hi)) = N3.frac (-18004313565721012439085609603249) (27509344916886059055988080640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110037379667544236223952322560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-719608270411 : Int) * 110037379667544236223952322560000 ≤ (-72017254263342072919359108840591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74727659479722343917013260304384 rfl
  have hInt80 : (-72017254263342072919359108840591 : Int) * 1099511627776 < ((-719608270411 : Int)+1) * 110037379667544236223952322560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35309720187821892306939062255615 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P03AtanValue.lo))) = N3.frac (-719608270411) 1099511627776 := root129_rdn_cert (-719608270411 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27509344916886059055988080640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-719608270405 : Int)-1) * 27509344916886059055988080640000 < (-18004313565721012439085609603249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7035638667393166816488011595775 rfl
  have hInt84 : (-18004313565721012439085609603249 : Int) * 1099511627776 ≤ (-719608270405 : Int) * 27509344916886059055988080640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20473706249492892239500069044224 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P03AtanValue.hi))) = N3.frac (-719608270405) 1099511627776 := root129_rup_cert (-719608270405 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082P03.g.lo = N3.frac (-719608270411) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-719608270411 : Int) * 1099511627776 = (-719608270411 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P03AtanValue.lo))) = q11EdgeS000G036082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082P03.g.hi = N3.frac (-719608270405) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-719608270405 : Int) * 1099511627776 = (-719608270405 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P03AtanValue.hi))) = q11EdgeS000G036082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082P03.l.lo = N3.frac (1268665732863) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268665732863 : Int) * 2199023255552 = (1268665732863 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.lo) = q11EdgeS000G036082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082P03.l.hi = N3.frac (317166433217) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317166433217 : Int) * 549755813888 = (317166433217 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P03LogValue.hi) = q11EdgeS000G036082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082P03.a.lo = N3.frac (1687532932309) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687532932309 : Int) * 1099511627776 = (1687532932309 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082P03AtanValue.lo = q11EdgeS000G036082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082P03.a.hi = N3.frac (1687532932311) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687532932311 : Int) * 1099511627776 = (1687532932311 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082P03AtanValue.hi = q11EdgeS000G036082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082P03_exact : edge (q11EdgeS000G036082X - pinnedEdge 3) q11EdgeS000G036082Y = q11EdgeS000G036082P03 := by
  rw [q11EdgeS000G036082P03U_exact]
  exact q11EdgeS000G036082P03AtU_exact

end Li2Lean.P0.Q11Data
end
