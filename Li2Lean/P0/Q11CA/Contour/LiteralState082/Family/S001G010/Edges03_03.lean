/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082P03U : Rat := ((139080925374895446831 : Rat) / 78242324077792251250)
def q11EdgeS001G010082P03LogArgument : Rat := ((19391570927852106873581459029615147942561 : Rat) / 6121861277094269060035444354543126562500)
def q11EdgeS001G010082P03AtanArgument : Rat := ((139080925374895446831 : Rat) / 6933045846875000000)
theorem q11EdgeS001G010082P03U_exact : q11EdgeS001G010082X - pinnedEdge 3 = q11EdgeS001G010082P03U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78242324077792251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 32 - (20 : Int) * 312969296311169005000) * (78242324077792251250 : Int) = (139080925374895446831 : Int) * 312969296311169005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G010082X - pinnedEdge 3) = N3.frac (139080925374895446831) (78242324077792251250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082P03U = N3.frac (139080925374895446831) (78242324077792251250) := rfl
  have hInt9 : (78242324077792251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78242324077792251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139080925374895446831 : Int) * 78242324077792251250 = (139080925374895446831 : Int) * 78242324077792251250 := rfl
  have hBridge12 : (q11EdgeS001G010082X - pinnedEdge 3) = q11EdgeS001G010082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082P03LogArgument_exact : q11EdgeS001G010082P03U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082P03LogArgument := by
  have hBridge1 : q11EdgeS001G010082P03U = N3.frac (139080925374895446831) (78242324077792251250) := rfl
  have hInt2 : (78242324077792251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78242324077792251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6121861277094269060035444354543126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139080925374895446831 : Int) * (139080925374895446831 : Int) * (6121861277094269060035444354543126562500 : Int) = (19343503803137236187634193404615147942561 : Int) * 78242324077792251250 * 78242324077792251250 := rfl
  have hBridge6 : (q11EdgeS001G010082P03U * q11EdgeS001G010082P03U) = N3.frac (19343503803137236187634193404615147942561) (6121861277094269060035444354543126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03U ^ 2) = (q11EdgeS001G010082P03U * q11EdgeS001G010082P03U) := pow_two q11EdgeS001G010082P03U
  have hBridge8 : (q11EdgeS001G010082P03U ^ 2) = N3.frac (19343503803137236187634193404615147942561) (6121861277094269060035444354543126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (6121861277094269060035444354543126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6121861277094269060035444354543126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19343503803137236187634193404615147942561 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 6121861277094269060035444354543126562500) * (6121861277094269060035444354543126562500 : Int) = (19391570927852106873581459029615147942561 : Int) * 6121861277094269060035444354543126562500 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082P03U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (19391570927852106873581459029615147942561) (6121861277094269060035444354543126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082P03LogArgument = N3.frac (19391570927852106873581459029615147942561) (6121861277094269060035444354543126562500) := rfl
  have hInt23 : (6121861277094269060035444354543126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6121861277094269060035444354543126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19391570927852106873581459029615147942561 : Int) * 6121861277094269060035444354543126562500 = (19391570927852106873581459029615147942561 : Int) * 6121861277094269060035444354543126562500 := rfl
  have hBridge26 : ((q11EdgeS001G010082P03U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082P03AtanArgument_exact : q11EdgeS001G010082P03U / q11EdgeS001G010082Y = q11EdgeS001G010082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G010082P03U = N3.frac (139080925374895446831) (78242324077792251250) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (78242324077792251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6933045846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139080925374895446831 : Int) * 62593859262233801 * (6933045846875000000 : Int) = (139080925374895446831 : Int) * 78242324077792251250 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082P03U / q11EdgeS001G010082Y) = N3.frac (139080925374895446831) (6933045846875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082P03AtanArgument = N3.frac (139080925374895446831) (6933045846875000000) := rfl
  have hInt10 : (6933045846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6933045846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139080925374895446831 : Int) * 6933045846875000000 = (139080925374895446831 : Int) * 6933045846875000000 := rfl
  have hBridge13 : (q11EdgeS001G010082P03U / q11EdgeS001G010082Y) = q11EdgeS001G010082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082P03LogK : Int := 2
def q11EdgeS001G010082P03LogDown : Rat := ((217675400819 : Rat) / 274877906944)
def q11EdgeS001G010082P03LogUp : Rat := ((870701603277 : Rat) / 1099511627776)
def q11EdgeS001G010082P03LogY : Rat := ((-57202506125 : Rat) / 492553307763)
theorem q11EdgeS001G010082P03LogK_exact : logRed q11EdgeS001G010082P03LogArgument = q11EdgeS001G010082P03LogK := by
  have hBridge1 : q11EdgeS001G010082P03LogArgument = N3.frac (19391570927852106873581459029615147942561) (6121861277094269060035444354543126562500) := rfl
  have hInt2 : (6121861277094269060035444354543126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2730960273112165860588864932008350742541 : Int) * 19391570927852106873581459029615147942561 + (-8650573320788667703859063336405216530171 : Int) * 6121861277094269060035444354543126562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082P03LogArgument.num = (19391570927852106873581459029615147942561 : Int) ∧ q11EdgeS001G010082P03LogArgument.den = (6121861277094269060035444354543126562500 : Nat) := N3.canonical hInt2 (2730960273112165860588864932008350742541) (-8650573320788667703859063336405216530171) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19391570927852106873581459029615147942561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19391570927852106873581459029615147942561 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19391570927852106873581459029615147942561 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6121861277094269060035444354543126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6121861277094269060035444354543126562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6121861277094269060035444354543126562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6121861277094269060035444354543126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12243722554188538120070888709086253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19391570927852106873581459029615147942561 : Int) * 1 * (12243722554188538120070888709086253125000 : Int) = (19391570927852106873581459029615147942561 : Int) * 6121861277094269060035444354543126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082P03LogArgument / pow2z (1 : Int)) = N3.frac (19391570927852106873581459029615147942561) (12243722554188538120070888709086253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12243722554188538120070888709086253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12243722554188538120070888709086253124999 rfl
  have hInt41 : (4 : Int) * 12243722554188538120070888709086253125000 < (19391570927852106873581459029615147942561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9199822566802168140460822252500431327682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G010082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G010082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19391570927852106873581459029615147942561 : Int) - (Nat.log2 6121861277094269060035444354543126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G010082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G010082P03LogDown_exact : rdn (q11EdgeS001G010082P03LogArgument / pow2z q11EdgeS001G010082P03LogK) = q11EdgeS001G010082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P03LogArgument = N3.frac (19391570927852106873581459029615147942561) (6121861277094269060035444354543126562500) := rfl
  have hInt10 : (6121861277094269060035444354543126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19391570927852106873581459029615147942561 : Int) * 1 * (24487445108377076240141777418172506250000 : Int) = (19391570927852106873581459029615147942561 : Int) * 6121861277094269060035444354543126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P03LogArgument / pow2z q11EdgeS001G010082P03LogK) = N3.frac (19391570927852106873581459029615147942561) (24487445108377076240141777418172506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24487445108377076240141777418172506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870701603276 : Int) * 24487445108377076240141777418172506250000 ≤ (19391570927852106873581459029615147942561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19464823305936681034071615334171985174336 rfl
  have hInt18 : (19391570927852106873581459029615147942561 : Int) * 1099511627776 < ((870701603276 : Int)+1) * 24487445108377076240141777418172506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5022621802440395206070162084000521075663 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082P03LogArgument / pow2z q11EdgeS001G010082P03LogK)) = N3.frac (870701603276) 1099511627776 := root129_rdn_cert (870701603276 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P03LogDown = N3.frac (217675400819) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870701603276 : Int) * 274877906944 = (217675400819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082P03LogArgument / pow2z q11EdgeS001G010082P03LogK)) = q11EdgeS001G010082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P03LogUp_exact : rup (q11EdgeS001G010082P03LogArgument / pow2z q11EdgeS001G010082P03LogK) = q11EdgeS001G010082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P03LogArgument = N3.frac (19391570927852106873581459029615147942561) (6121861277094269060035444354543126562500) := rfl
  have hInt10 : (6121861277094269060035444354543126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19391570927852106873581459029615147942561 : Int) * 1 * (24487445108377076240141777418172506250000 : Int) = (19391570927852106873581459029615147942561 : Int) * 6121861277094269060035444354543126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P03LogArgument / pow2z q11EdgeS001G010082P03LogK) = N3.frac (19391570927852106873581459029615147942561) (24487445108377076240141777418172506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24487445108377076240141777418172506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870701603277 : Int)-1) * 24487445108377076240141777418172506250000 < (19391570927852106873581459029615147942561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19464823305936681034071615334171985174335 rfl
  have hInt18 : (19391570927852106873581459029615147942561 : Int) * 1099511627776 ≤ (870701603277 : Int) * 24487445108377076240141777418172506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5022621802440395206070162084000521075664 rfl
  have hBridge19 : (rup (q11EdgeS001G010082P03LogArgument / pow2z q11EdgeS001G010082P03LogK)) = N3.frac (870701603277) 1099511627776 := root129_rup_cert (870701603277 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P03LogUp = N3.frac (870701603277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870701603277 : Int) * 1099511627776 = (870701603277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082P03LogArgument / pow2z q11EdgeS001G010082P03LogK)) = q11EdgeS001G010082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P03LogY_exact : logCoordinate q11EdgeS001G010082P03LogDown = q11EdgeS001G010082P03LogY := by
  have hBridge1 : q11EdgeS001G010082P03LogDown = N3.frac (217675400819) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((217675400819 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-57202506125 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082P03LogDown - (1 : Rat)) = N3.frac (-57202506125) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((217675400819 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (492553307763 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082P03LogDown + (1 : Rat)) = N3.frac (492553307763) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57202506125 : Int) * 274877906944 * (492553307763 : Int) = (-57202506125 : Int) * 274877906944 * (492553307763 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082P03LogDown - (1 : Rat)) / (q11EdgeS001G010082P03LogDown + (1 : Rat))) = N3.frac (-57202506125) (492553307763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082P03LogDown = ((q11EdgeS001G010082P03LogDown - (1 : Rat)) / (q11EdgeS001G010082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082P03LogDown = N3.frac (-57202506125) (492553307763) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt23 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57202506125 : Int) * 492553307763 = (-57202506125 : Int) * 492553307763 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082P03LogDown = q11EdgeS001G010082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082P03LogH0 : Rat := ((65011039676611290042941707086421015608504728316714731812095824191104164011011726955989600668711024498460925996875546748 : Rat) / 64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373)
def q11EdgeS001G010082P03LogH1 : Rat := ((89645738943168521087333445856921095697303505321409798609233066634285525872718709990600154657839 : Rat) / 266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517)
def q11EdgeS001G010082P03LogH2 : Rat := ((1110242823734250591494823509090318032833437471728891345363456345728035168 : Rat) / 5497689008137995640802934640111379688948978601371423544025407812987441465)
def q11EdgeS001G010082P03LogH3 : Rat := ((654315866424956718429004100684139903654452453671 : Rat) / 4532143839936387992463343672266495121076555863197)
def q11EdgeS001G010082P03LogH4 : Rat := ((299793945692647168816276 : Rat) / 2668696370870998556705859)
def q11EdgeS001G010082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P03LogP1 : Rat := ((3272126706980662515625 : Rat) / 242608760988272596064169)
def q11EdgeS001G010082P03LogP2 : Rat := ((10706813186536114450861108532051953369140625 : Rat) / 58859010908264779122900567172292144429565660561)
def q11EdgeS001G010082P03LogP3 : Rat := ((35034049374317550081970586301786023739149934866207889556884765625 : Rat) / 14279711709449339326760869195094492698568775587977723490975085228538809)
def q11EdgeS001G010082P03LogP4 : Rat := ((114635848611383625139657150475524023894388127084380116291931474543190062046051025390625 : Rat) / 3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721)
def q11EdgeS001G010082P03LogP5 : Rat := ((375103021818700455110611270596210931064756068424515364000915071661306919170320975977928377687931060791015625 : Rat) / 840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849)
def q11EdgeS001G010082P03LogP6 : Rat := ((1227384615562119922377051373479558766200471152118507213492875081703466096057145019418149417329154195240713306702673435211181640625 : Rat) / 203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481)
theorem q11EdgeS001G010082P03LogH6_exact : hsum (q11EdgeS001G010082P03LogY ^ 2) 6 0 = q11EdgeS001G010082P03LogH6 := by
  have hBridge1 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt2 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge6 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge8 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082P03LogH5_exact : hsum (q11EdgeS001G010082P03LogY ^ 2) 5 1 = q11EdgeS001G010082P03LogH5 := by
  have hBridge1 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt2 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge6 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge8 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3272126706980662515625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 242608760988272596064169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH6)) = q11EdgeS001G010082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 5 0 q11EdgeS001G010082P03LogH6 q11EdgeS001G010082P03LogH5 q11EdgeS001G010082P03LogH6_exact hBridge32
theorem q11EdgeS001G010082P03LogH4_exact : hsum (q11EdgeS001G010082P03LogY ^ 2) 4 2 = q11EdgeS001G010082P03LogH4 := by
  have hBridge1 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt2 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge6 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge8 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P03LogH4 = N3.frac (299793945692647168816276) (2668696370870998556705859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2668696370870998556705859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3272126706980662515625 : Int) * (1 : Int) * (2668696370870998556705859 : Int) = (3272126706980662515625 : Int) * 242608760988272596064169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH5) = N3.frac (3272126706980662515625) (2668696370870998556705859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2668696370870998556705859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2668696370870998556705859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2668696370870998556705859 + (3272126706980662515625 : Int) * 9) * (2668696370870998556705859 : Int) = (299793945692647168816276 : Int) * 9 * 2668696370870998556705859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH5)) = N3.frac (299793945692647168816276) (2668696370870998556705859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2668696370870998556705859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2668696370870998556705859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299793945692647168816276 : Int) * 2668696370870998556705859 = (299793945692647168816276 : Int) * 2668696370870998556705859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH5)) = q11EdgeS001G010082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 4 1 q11EdgeS001G010082P03LogH5 q11EdgeS001G010082P03LogH4 q11EdgeS001G010082P03LogH5_exact hBridge32
theorem q11EdgeS001G010082P03LogH3_exact : hsum (q11EdgeS001G010082P03LogY ^ 2) 3 3 = q11EdgeS001G010082P03LogH3 := by
  have hBridge1 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt2 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge6 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge8 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P03LogH3 = N3.frac (654315866424956718429004100684139903654452453671) (4532143839936387992463343672266495121076555863197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P03LogH4 = N3.frac (299793945692647168816276) (2668696370870998556705859) := rfl
  have hInt19 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2668696370870998556705859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647449119990912570351906238895213588725222266171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3272126706980662515625 : Int) * (299793945692647168816276 : Int) * (647449119990912570351906238895213588725222266171 : Int) = (980963776292021153871123112703759275604312500 : Int) * 242608760988272596064169 * 2668696370870998556705859 := rfl
  have hBridge23 : ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH4) = N3.frac (980963776292021153871123112703759275604312500) (647449119990912570351906238895213588725222266171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647449119990912570351906238895213588725222266171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4532143839936387992463343672266495121076555863197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 647449119990912570351906238895213588725222266171 + (980963776292021153871123112703759275604312500 : Int) * 7) * (4532143839936387992463343672266495121076555863197 : Int) = (654315866424956718429004100684139903654452453671 : Int) * 7 * 647449119990912570351906238895213588725222266171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH4)) = N3.frac (654315866424956718429004100684139903654452453671) (4532143839936387992463343672266495121076555863197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4532143839936387992463343672266495121076555863197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4532143839936387992463343672266495121076555863197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (654315866424956718429004100684139903654452453671 : Int) * 4532143839936387992463343672266495121076555863197 = (654315866424956718429004100684139903654452453671 : Int) * 4532143839936387992463343672266495121076555863197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH4)) = q11EdgeS001G010082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 3 2 q11EdgeS001G010082P03LogH4 q11EdgeS001G010082P03LogH3 q11EdgeS001G010082P03LogH4_exact hBridge32
theorem q11EdgeS001G010082P03LogH2_exact : hsum (q11EdgeS001G010082P03LogY ^ 2) 2 4 = q11EdgeS001G010082P03LogH2 := by
  have hBridge1 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt2 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge6 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge8 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P03LogH2 = N3.frac (1110242823734250591494823509090318032833437471728891345363456345728035168) (5497689008137995640802934640111379688948978601371423544025407812987441465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P03LogH3 = N3.frac (654315866424956718429004100684139903654452453671) (4532143839936387992463343672266495121076555863197) := rfl
  have hInt19 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4532143839936387992463343672266495121076555863197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1099537801627599128160586928022275937789795720274284708805081562597488293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3272126706980662515625 : Int) * (654315866424956718429004100684139903654452453671 : Int) * (1099537801627599128160586928022275937789795720274284708805081562597488293 : Int) = (2141004421330292666847316213608419008728350290921327311674956626109375 : Int) * 242608760988272596064169 * 4532143839936387992463343672266495121076555863197 := rfl
  have hBridge23 : ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH3) = N3.frac (2141004421330292666847316213608419008728350290921327311674956626109375) (1099537801627599128160586928022275937789795720274284708805081562597488293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1099537801627599128160586928022275937789795720274284708805081562597488293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5497689008137995640802934640111379688948978601371423544025407812987441465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1099537801627599128160586928022275937789795720274284708805081562597488293 + (2141004421330292666847316213608419008728350290921327311674956626109375 : Int) * 5) * (5497689008137995640802934640111379688948978601371423544025407812987441465 : Int) = (1110242823734250591494823509090318032833437471728891345363456345728035168 : Int) * 5 * 1099537801627599128160586928022275937789795720274284708805081562597488293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH3)) = N3.frac (1110242823734250591494823509090318032833437471728891345363456345728035168) (5497689008137995640802934640111379688948978601371423544025407812987441465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5497689008137995640802934640111379688948978601371423544025407812987441465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5497689008137995640802934640111379688948978601371423544025407812987441465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1110242823734250591494823509090318032833437471728891345363456345728035168 : Int) * 5497689008137995640802934640111379688948978601371423544025407812987441465 = (1110242823734250591494823509090318032833437471728891345363456345728035168 : Int) * 5497689008137995640802934640111379688948978601371423544025407812987441465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH3)) = q11EdgeS001G010082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 2 3 q11EdgeS001G010082P03LogH3 q11EdgeS001G010082P03LogH2 q11EdgeS001G010082P03LogH3_exact hBridge32
theorem q11EdgeS001G010082P03LogH1_exact : hsum (q11EdgeS001G010082P03LogY ^ 2) 1 5 = q11EdgeS001G010082P03LogH1 := by
  have hBridge1 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt2 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge6 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge8 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P03LogH1 = N3.frac (89645738943168521087333445856921095697303505321409798609233066634285525872718709990600154657839) (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P03LogH2 = N3.frac (1110242823734250591494823509090318032833437471728891345363456345728035168) (5497689008137995640802934640111379688948978601371423544025407812987441465) := rfl
  have hInt19 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5497689008137995640802934640111379688948978601371423544025407812987441465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3272126706980662515625 : Int) * (1110242823734250591494823509090318032833437471728891345363456345728035168 : Int) * (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 : Int) = (726571038954893105560868421276104250571515387686993100115565838011658133213304259587869900000 : Int) * 242608760988272596064169 * 5497689008137995640802934640111379688948978601371423544025407812987441465 := rfl
  have hBridge23 : ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH2) = N3.frac (726571038954893105560868421276104250571515387686993100115565838011658133213304259587869900000) (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 + (726571038954893105560868421276104250571515387686993100115565838011658133213304259587869900000 : Int) * 3) * (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 : Int) = (89645738943168521087333445856921095697303505321409798609233066634285525872718709990600154657839 : Int) * 3 * 266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH2)) = N3.frac (89645738943168521087333445856921095697303505321409798609233066634285525872718709990600154657839) (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89645738943168521087333445856921095697303505321409798609233066634285525872718709990600154657839 : Int) * 266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 = (89645738943168521087333445856921095697303505321409798609233066634285525872718709990600154657839 : Int) * 266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH2)) = q11EdgeS001G010082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 1 4 q11EdgeS001G010082P03LogH2 q11EdgeS001G010082P03LogH1 q11EdgeS001G010082P03LogH2_exact hBridge32
theorem q11EdgeS001G010082P03LogH0_exact : hsum (q11EdgeS001G010082P03LogY ^ 2) 0 6 = q11EdgeS001G010082P03LogH0 := by
  have hBridge1 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt2 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge6 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge8 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P03LogH0 = N3.frac (65011039676611290042941707086421015608504728316714731812095824191104164011011726955989600668711024498460925996875546748) (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P03LogH1 = N3.frac (89645738943168521087333445856921095697303505321409798609233066634285525872718709990600154657839) (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517) := rfl
  have hInt19 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3272126706980662515625 : Int) * (89645738943168521087333445856921095697303505321409798609233066634285525872718709990600154657839 : Int) * (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 : Int) = (293332216562958149975457597313251849503176467473247134656977482787978329914888543462978128721032051918604454866234375 : Int) * 242608760988272596064169 * 266757503712640883945317732306934974340195969801168416527352502388821603218516217193036854273517 := rfl
  have hBridge23 : ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH1) = N3.frac (293332216562958149975457597313251849503176467473247134656977482787978329914888543462978128721032051918604454866234375) (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 + (293332216562958149975457597313251849503176467473247134656977482787978329914888543462978128721032051918604454866234375 : Int) * 1) * (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 : Int) = (65011039676611290042941707086421015608504728316714731812095824191104164011011726955989600668711024498460925996875546748 : Int) * 1 * 64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH1)) = N3.frac (65011039676611290042941707086421015608504728316714731812095824191104164011011726955989600668711024498460925996875546748) (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65011039676611290042941707086421015608504728316714731812095824191104164011011726955989600668711024498460925996875546748 : Int) * 64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 = (65011039676611290042941707086421015608504728316714731812095824191104164011011726955989600668711024498460925996875546748 : Int) * 64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P03LogY ^ 2) * q11EdgeS001G010082P03LogH1)) = q11EdgeS001G010082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 0 5 q11EdgeS001G010082P03LogH1 q11EdgeS001G010082P03LogH0 q11EdgeS001G010082P03LogH1_exact hBridge32
theorem q11EdgeS001G010082P03LogP0_exact : (q11EdgeS001G010082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P03LogP0 := by
  have hBridge1 : q11EdgeS001G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082P03LogP1_exact : (q11EdgeS001G010082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P03LogP1 := by
  have hBridge1 : q11EdgeS001G010082P03LogP1 = N3.frac (3272126706980662515625) (242608760988272596064169) := rfl
  have hBridge2 : q11EdgeS001G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt4 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge8 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge10 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3272126706980662515625 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 1 * 242608760988272596064169 := rfl
  have hBridge15 : (q11EdgeS001G010082P03LogP0 * (q11EdgeS001G010082P03LogY ^ 2)) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3272126706980662515625 : Int) * 242608760988272596064169 = (3272126706980662515625 : Int) * 242608760988272596064169 := rfl
  have hBridge19 : (q11EdgeS001G010082P03LogP0 * (q11EdgeS001G010082P03LogY ^ 2)) = q11EdgeS001G010082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 0 q11EdgeS001G010082P03LogP0 q11EdgeS001G010082P03LogP1 q11EdgeS001G010082P03LogP0_exact hBridge19
theorem q11EdgeS001G010082P03LogP2_exact : (q11EdgeS001G010082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P03LogP2 := by
  have hBridge1 : q11EdgeS001G010082P03LogP2 = N3.frac (10706813186536114450861108532051953369140625) (58859010908264779122900567172292144429565660561) := rfl
  have hBridge2 : q11EdgeS001G010082P03LogP1 = N3.frac (3272126706980662515625) (242608760988272596064169) := rfl
  have hBridge3 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt4 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge8 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge10 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge9.trans hBridge8
  have hInt11 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58859010908264779122900567172292144429565660561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3272126706980662515625 : Int) * (3272126706980662515625 : Int) * (58859010908264779122900567172292144429565660561 : Int) = (10706813186536114450861108532051953369140625 : Int) * 242608760988272596064169 * 242608760988272596064169 := rfl
  have hBridge15 : (q11EdgeS001G010082P03LogP1 * (q11EdgeS001G010082P03LogY ^ 2)) = N3.frac (10706813186536114450861108532051953369140625) (58859010908264779122900567172292144429565660561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58859010908264779122900567172292144429565660561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58859010908264779122900567172292144429565660561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10706813186536114450861108532051953369140625 : Int) * 58859010908264779122900567172292144429565660561 = (10706813186536114450861108532051953369140625 : Int) * 58859010908264779122900567172292144429565660561 := rfl
  have hBridge19 : (q11EdgeS001G010082P03LogP1 * (q11EdgeS001G010082P03LogY ^ 2)) = q11EdgeS001G010082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 1 q11EdgeS001G010082P03LogP1 q11EdgeS001G010082P03LogP2 q11EdgeS001G010082P03LogP1_exact hBridge19
theorem q11EdgeS001G010082P03LogP3_exact : (q11EdgeS001G010082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P03LogP3 := by
  have hBridge1 : q11EdgeS001G010082P03LogP3 = N3.frac (35034049374317550081970586301786023739149934866207889556884765625) (14279711709449339326760869195094492698568775587977723490975085228538809) := rfl
  have hBridge2 : q11EdgeS001G010082P03LogP2 = N3.frac (10706813186536114450861108532051953369140625) (58859010908264779122900567172292144429565660561) := rfl
  have hBridge3 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt4 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge8 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge10 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge9.trans hBridge8
  have hInt11 : (58859010908264779122900567172292144429565660561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14279711709449339326760869195094492698568775587977723490975085228538809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10706813186536114450861108532051953369140625 : Int) * (3272126706980662515625 : Int) * (14279711709449339326760869195094492698568775587977723490975085228538809 : Int) = (35034049374317550081970586301786023739149934866207889556884765625 : Int) * 58859010908264779122900567172292144429565660561 * 242608760988272596064169 := rfl
  have hBridge15 : (q11EdgeS001G010082P03LogP2 * (q11EdgeS001G010082P03LogY ^ 2)) = N3.frac (35034049374317550081970586301786023739149934866207889556884765625) (14279711709449339326760869195094492698568775587977723490975085228538809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14279711709449339326760869195094492698568775587977723490975085228538809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14279711709449339326760869195094492698568775587977723490975085228538809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35034049374317550081970586301786023739149934866207889556884765625 : Int) * 14279711709449339326760869195094492698568775587977723490975085228538809 = (35034049374317550081970586301786023739149934866207889556884765625 : Int) * 14279711709449339326760869195094492698568775587977723490975085228538809 := rfl
  have hBridge19 : (q11EdgeS001G010082P03LogP2 * (q11EdgeS001G010082P03LogY ^ 2)) = q11EdgeS001G010082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 2 q11EdgeS001G010082P03LogP2 q11EdgeS001G010082P03LogP3 q11EdgeS001G010082P03LogP2_exact hBridge19
theorem q11EdgeS001G010082P03LogP4_exact : (q11EdgeS001G010082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P03LogP4 := by
  have hBridge1 : q11EdgeS001G010082P03LogP4 = N3.frac (114635848611383625139657150475524023894388127084380116291931474543190062046051025390625) (3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721) := rfl
  have hBridge2 : q11EdgeS001G010082P03LogP3 = N3.frac (35034049374317550081970586301786023739149934866207889556884765625) (14279711709449339326760869195094492698568775587977723490975085228538809) := rfl
  have hBridge3 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt4 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge8 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge10 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge9.trans hBridge8
  have hInt11 : (14279711709449339326760869195094492698568775587977723490975085228538809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35034049374317550081970586301786023739149934866207889556884765625 : Int) * (3272126706980662515625 : Int) * (3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721 : Int) = (114635848611383625139657150475524023894388127084380116291931474543190062046051025390625 : Int) * 14279711709449339326760869195094492698568775587977723490975085228538809 * 242608760988272596064169 := rfl
  have hBridge15 : (q11EdgeS001G010082P03LogP3 * (q11EdgeS001G010082P03LogY ^ 2)) = N3.frac (114635848611383625139657150475524023894388127084380116291931474543190062046051025390625) (3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114635848611383625139657150475524023894388127084380116291931474543190062046051025390625 : Int) * 3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721 = (114635848611383625139657150475524023894388127084380116291931474543190062046051025390625 : Int) * 3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721 := rfl
  have hBridge19 : (q11EdgeS001G010082P03LogP3 * (q11EdgeS001G010082P03LogY ^ 2)) = q11EdgeS001G010082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 3 q11EdgeS001G010082P03LogP3 q11EdgeS001G010082P03LogP4 q11EdgeS001G010082P03LogP3_exact hBridge19
theorem q11EdgeS001G010082P03LogP5_exact : (q11EdgeS001G010082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P03LogP5 := by
  have hBridge1 : q11EdgeS001G010082P03LogP5 = N3.frac (375103021818700455110611270596210931064756068424515364000915071661306919170320975977928377687931060791015625) (840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849) := rfl
  have hBridge2 : q11EdgeS001G010082P03LogP4 = N3.frac (114635848611383625139657150475524023894388127084380116291931474543190062046051025390625) (3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721) := rfl
  have hBridge3 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt4 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge8 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge10 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge9.trans hBridge8
  have hInt11 : (3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114635848611383625139657150475524023894388127084380116291931474543190062046051025390625 : Int) * (3272126706980662515625 : Int) * (840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849 : Int) = (375103021818700455110611270596210931064756068424515364000915071661306919170320975977928377687931060791015625 : Int) * 3464383165099232259030100419570584082340207400015174240614967563491189652188522301208270834721 * 242608760988272596064169 := rfl
  have hBridge15 : (q11EdgeS001G010082P03LogP4 * (q11EdgeS001G010082P03LogY ^ 2)) = N3.frac (375103021818700455110611270596210931064756068424515364000915071661306919170320975977928377687931060791015625) (840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375103021818700455110611270596210931064756068424515364000915071661306919170320975977928377687931060791015625 : Int) * 840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849 = (375103021818700455110611270596210931064756068424515364000915071661306919170320975977928377687931060791015625 : Int) * 840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849 := rfl
  have hBridge19 : (q11EdgeS001G010082P03LogP4 * (q11EdgeS001G010082P03LogY ^ 2)) = q11EdgeS001G010082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 4 q11EdgeS001G010082P03LogP4 q11EdgeS001G010082P03LogP5 q11EdgeS001G010082P03LogP4_exact hBridge19
theorem q11EdgeS001G010082P03LogP6_exact : (q11EdgeS001G010082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P03LogP6 := by
  have hBridge1 : q11EdgeS001G010082P03LogP6 = N3.frac (1227384615562119922377051373479558766200471152118507213492875081703466096057145019418149417329154195240713306702673435211181640625) (203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481) := rfl
  have hBridge2 : q11EdgeS001G010082P03LogP5 = N3.frac (375103021818700455110611270596210931064756068424515364000915071661306919170320975977928377687931060791015625) (840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849) := rfl
  have hBridge3 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hInt4 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge8 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge10 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge9.trans hBridge8
  have hInt11 : (840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375103021818700455110611270596210931064756068424515364000915071661306919170320975977928377687931060791015625 : Int) * (3272126706980662515625 : Int) * (203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481 : Int) = (1227384615562119922377051373479558766200471152118507213492875081703466096057145019418149417329154195240713306702673435211181640625 : Int) * 840489707273354959648912331027373555311708465574564736070634372835275138715543356006839253766103798007043136909211849 * 242608760988272596064169 := rfl
  have hBridge15 : (q11EdgeS001G010082P03LogP5 * (q11EdgeS001G010082P03LogY ^ 2)) = N3.frac (1227384615562119922377051373479558766200471152118507213492875081703466096057145019418149417329154195240713306702673435211181640625) (203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1227384615562119922377051373479558766200471152118507213492875081703466096057145019418149417329154195240713306702673435211181640625 : Int) * 203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481 = (1227384615562119922377051373479558766200471152118507213492875081703466096057145019418149417329154195240713306702673435211181640625 : Int) * 203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481 := rfl
  have hBridge19 : (q11EdgeS001G010082P03LogP5 * (q11EdgeS001G010082P03LogY ^ 2)) = q11EdgeS001G010082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03LogY ^ 2) 5 q11EdgeS001G010082P03LogP5 q11EdgeS001G010082P03LogP6 q11EdgeS001G010082P03LogP5_exact hBridge19
def q11EdgeS001G010082P03LogPositive : QI := ⟨((1267706453503 : Rat) / 1099511627776), ((316926613377 : Rat) / 274877906944)⟩
theorem q11EdgeS001G010082P03LogPositive_exact : logPos q11EdgeS001G010082P03LogArgument q11EdgeS001G010082P03LogK = q11EdgeS001G010082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082P03LogArgument q11EdgeS001G010082P03LogK q11EdgeS001G010082P03LogDown q11EdgeS001G010082P03LogUp q11EdgeS001G010082P03LogY q11EdgeS001G010082P03LogH0 q11EdgeS001G010082P03LogP6 q11EdgeS001G010082P03LogPositive
    q11EdgeS001G010082P03LogDown_exact q11EdgeS001G010082P03LogUp_exact q11EdgeS001G010082P03LogY_exact q11EdgeS001G010082P03LogH0_exact q11EdgeS001G010082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P03LogDown = N3.frac (217675400819) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G010082P03LogUp = N3.frac (870701603277) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P03LogY = N3.frac (-57202506125) (492553307763) := rfl
  have hBridge7 : q11EdgeS001G010082P03LogH0 = N3.frac (65011039676611290042941707086421015608504728316714731812095824191104164011011726955989600668711024498460925996875546748) (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373) := rfl
  have hBridge8 : q11EdgeS001G010082P03LogP6 = N3.frac (1227384615562119922377051373479558766200471152118507213492875081703466096057145019418149417329154195240713306702673435211181640625) (203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (217675400819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217675400818 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (492553307763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492553307762 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57202506125 : Int) * 1 < (0 : Int) * 492553307763 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57202506124 rfl
  have hBridge16 : q11EdgeS001G010082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082P03LogY) = N3.frac (57202506125) (492553307763) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57202506125) (492553307763))
  have hInt18 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57202506125 : Int) * (65011039676611290042941707086421015608504728316714731812095824191104164011011726955989600668711024498460925996875546748 : Int) * (31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 : Int) = (-3718794395293975337925524512628954049674212323628335386359143732378559112352902878646822737688246474728236172409445193715193831500 : Int) * 492553307763 * 64717707460048331892966249489107763759001551849241484677438846708316185681096838412526622539989992446542321542009312373 := rfl
  have hBridge22 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0) = N3.frac (-3718794395293975337925524512628954049674212323628335386359143732378559112352902878646822737688246474728236172409445193715193831500) (31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3718794395293975337925524512628954049674212323628335386359143732378559112352902878646822737688246474728236172409445193715193831500 : Int) * (31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 : Int) = (-7437588790587950675851049025257908099348424647256670772718287464757118224705805757293645475376492949456472344818890387430387663000 : Int) * 1 * 31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) = N3.frac (-7437588790587950675851049025257908099348424647256670772718287464757118224705805757293645475376492949456472344818890387430387663000) (31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100436626998534240346392393092202897213816816523636985390444710275504808606816532523754835806887393945551815724283121613164546244493410987148145709328003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57202506125 : Int) * (1227384615562119922377051373479558766200471152118507213492875081703466096057145019418149417329154195240713306702673435211181640625 : Int) * (100436626998534240346392393092202897213816816523636985390444710275504808606816532523754835806887393945551815724283121613164546244493410987148145709328003 : Int) = (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125 : Int) * 492553307763 * 203910166504984572772524627606990376677509870253895086297172621420978701220271745110194731243188697151512252048851381074761401377517219138481 := rfl
  have hBridge32 : ((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) = N3.frac (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125) (100436626998534240346392393092202897213816816523636985390444710275504808606816532523754835806887393945551815724283121613164546244493410987148145709328003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (492553307763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57202506125 : Int) * (-57202506125 : Int) * (242608760988272596064169 : Int) = (3272126706980662515625 : Int) * 492553307763 * 492553307763 := rfl
  have hBridge37 : (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) = N3.frac (3272126706980662515625) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082P03LogY ^ 2) = (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogY) := pow_two q11EdgeS001G010082P03LogY
  have hBridge39 : (q11EdgeS001G010082P03LogY ^ 2) = N3.frac (3272126706980662515625) (242608760988272596064169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 242608760988272596064169 - (3272126706980662515625 : Int) * 1) * (242608760988272596064169 : Int) = (239336634281291933548544 : Int) * 1 * 242608760988272596064169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2)) = N3.frac (239336634281291933548544) (242608760988272596064169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (100436626998534240346392393092202897213816816523636985390444710275504808606816532523754835806887393945551815724283121613164546244493410987148145709328003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (242608760988272596064169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (99082012399200603509716552489454103597239824232291242476120305067527791263430480568901241862356410429397623794789549752315482673077668146954013012656128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (239336634281291933548544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125 : Int) * 242608760988272596064169 * (99082012399200603509716552489454103597239824232291242476120305067527791263430480568901241862356410429397623794789549752315482673077668146954013012656128 : Int) = (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125 : Int) * 100436626998534240346392393092202897213816816523636985390444710275504808606816532523754835806887393945551815724283121613164546244493410987148145709328003 * (239336634281291933548544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))) = N3.frac (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125) (99082012399200603509716552489454103597239824232291242476120305067527791263430480568901241862356410429397623794789549752315482673077668146954013012656128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (99082012399200603509716552489454103597239824232291242476120305067527791263430480568901241862356410429397623794789549752315482673077668146954013012656128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (49541006199600301754858276244727051798619912116145621238060152533763895631715240284450620931178205214698811897394774876157741336538834073477006506328064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125 : Int) * (49541006199600301754858276244727051798619912116145621238060152533763895631715240284450620931178205214698811897394774876157741336538834073477006506328064 : Int) = (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125 : Int) * 1 * 99082012399200603509716552489454103597239824232291242476120305067527791263430480568901241862356410429397623794789549752315482673077668146954013012656128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2)))) = N3.frac (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125) (49541006199600301754858276244727051798619912116145621238060152533763895631715240284450620931178205214698811897394774876157741336538834073477006506328064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G010082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G010082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G010082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((870701603277 : Int) * 274877906944 - (217675400819 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G010082P03LogUp - q11EdgeS001G010082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870701603276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (217675400819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (870701603276 : Int) = (1 : Int) * 1099511627776 * (217675400819 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082P03LogUp - q11EdgeS001G010082P03LogDown) / q11EdgeS001G010082P03LogDown) = N3.frac (1) (870701603276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (49541006199600301754858276244727051798619912116145621238060152533763895631715240284450620931178205214698811897394774876157741336538834073477006506328064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3814657477369223235124087270843982988493733232943212835330631745099819963642073501902697811700721801531808516099397665464146082913490223657729500987260928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7437588790587950675851049025257908099348424647256670772718287464757118224705805757293645475376492949456472344818890387430387663000 : Int) * 49541006199600301754858276244727051798619912116145621238060152533763895631715240284450620931178205214698811897394774876157741336538834073477006506328064 - (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125 : Int) * 31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599) * (3814657477369223235124087270843982988493733232943212835330631745099819963642073501902697811700721801531808516099397665464146082913490223657729500987260928 : Int) = (-890043734159198493431023924377329112195814706257311385226998878384965711553046499505712365532202356551475725888286088177926343660974965125526686178601625 : Int) * 31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 * 49541006199600301754858276244727051798619912116145621238060152533763895631715240284450620931178205214698811897394774876157741336538834073477006506328064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))))) = N3.frac (-890043734159198493431023924377329112195814706257311385226998878384965711553046499505712365532202356551475725888286088177926343660974965125526686178601625) (3814657477369223235124087270843982988493733232943212835330631745099819963642073501902697811700721801531808516099397665464146082913490223657729500987260928) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3814657477369223235124087270843982988493733232943212835330631745099819963642073501902697811700721801531808516099397665464146082913490223657729500987260928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1818970431027042024194759021207801336523882500144583146729770538854513150998150587989186197138176823392776735353182633144448319870705711201538801664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-890043734159198493431023924377329112195814706257311385226998878384965711553046499505712365532202356551475725888286088177926343660974965125526686178601625 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3814657477369223235124087270843982988493733232943212835330631745099819963642073501902697811700721801531808516099397665464146082913490223657729500987260928) * (1818970431027042024194759021207801336523882500144583146729770538854513150998150587989186197138176823392776735353182633144448319870705711201538801664000000000000000000000 : Int) = (2097222526703635424601181468215218793494168684180281820508551951609833366906818285499837853497303015537609446002106887379613808026021178474277463772066301919349543861651 : Int) * 3814657477369223235124087270843982988493733232943212835330631745099819963642073501902697811700721801531808516099397665464146082913490223657729500987260928 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))))) + ((q11EdgeS001G010082P03LogK : Rat) * L2.lo)) = N3.frac (2097222526703635424601181468215218793494168684180281820508551951609833366906818285499837853497303015537609446002106887379613808026021178474277463772066301919349543861651) (1818970431027042024194759021207801336523882500144583146729770538854513150998150587989186197138176823392776735353182633144448319870705711201538801664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (49541006199600301754858276244727051798619912116145621238060152533763895631715240284450620931178205214698811897394774876157741336538834073477006506328064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7437588790587950675851049025257908099348424647256670772718287464757118224705805757293645475376492949456472344818890387430387663000 : Int) * 49541006199600301754858276244727051798619912116145621238060152533763895631715240284450620931178205214698811897394774876157741336538834073477006506328064 + (70209475989422935177757805750904122885879894056944715605682869505002394793438676323279935980936123994326348776028680731542408466339111328125 : Int) * 31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599) * (1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976 : Int) = (-296681244716128744709550930786651470036725157110961960514076464060563516549758710235840936459472415470137187597719943488805975609439144740570154344690125 : Int) * 31876920880284987045730973459580337879060189129594042780433585045333041697295544822011505866370623524461805427685817570670272851599 * 49541006199600301754858276244727051798619912116145621238060152533763895631715240284450620931178205214698811897394774876157741336538834073477006506328064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))))) = N3.frac (-296681244716128744709550930786651470036725157110961960514076464060563516549758710235840936459472415470137187597719943488805975609439144740570154344690125) (1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870701603276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-296681244716128744709550930786651470036725157110961960514076464060563516549758710235840936459472415470137187597719943488805975609439144740570154344690125 : Int) * 870701603276 + (1 : Int) * 1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976) * (1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976 : Int) = (-296681244714668367827652226247758689370878314134159896348453198785914053547414815926314657028463972178064931872357898578800366228862600839802001104089549 : Int) * 1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976 * 870701603276 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))))) + ((q11EdgeS001G010082P03LogUp - q11EdgeS001G010082P03LogDown) / q11EdgeS001G010082P03LogDown)) = N3.frac (-296681244714668367827652226247758689370878314134159896348453198785914053547414815926314657028463972178064931872357898578800366228862600839802001104089549) (1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (606323477009014008064919673735933778841294166714861048909923512951504383666050195996395399046058941130925578451060877714816106623568570400512933888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-296681244714668367827652226247758689370878314134159896348453198785914053547414815926314657028463972178064931872357898578800366228862600839802001104089549 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976) * (606323477009014008064919673735933778841294166714861048909923512951504383666050195996395399046058941130925578451060877714816106623568570400512933888000000000000000000000 : Int) = (699074175570293399163709239803834599457949127000580794430061577306679923003010924067421593429513073072721966234338172137978985903417638844925070879725829386724343873743 : Int) * 1271552492456407745041362423614660996164577744314404278443543915033273321214024500634232603900240600510602838699799221821382027637830074552576500329086976 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))))) + ((q11EdgeS001G010082P03LogUp - q11EdgeS001G010082P03LogDown) / q11EdgeS001G010082P03LogDown)) + ((q11EdgeS001G010082P03LogK : Rat) * L2.hi)) = N3.frac (699074175570293399163709239803834599457949127000580794430061577306679923003010924067421593429513073072721966234338172137978985903417638844925070879725829386724343873743) (606323477009014008064919673735933778841294166714861048909923512951504383666050195996395399046058941130925578451060877714816106623568570400512933888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1818970431027042024194759021207801336523882500144583146729770538854513150998150587989186197138176823392776735353182633144448319870705711201538801664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267706453503 : Int) * 1818970431027042024194759021207801336523882500144583146729770538854513150998150587989186197138176823392776735353182633144448319870705711201538801664000000000000000000000 ≤ (2097222526703635424601181468215218793494168684180281820508551951609833366906818285499837853497303015537609446002106887379613808026021178474277463772066301919349543861651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295094859621673595023425209885702388411339032677334322961338158295416791262833993723904209103018559460563260900208604177258659792531203783533633348690042446999952818176 rfl
  have hInt115 : (2097222526703635424601181468215218793494168684180281820508551951609833366906818285499837853497303015537609446002106887379613808026021178474277463772066301919349543861651 : Int) * 1099511627776 < ((1267706453503 : Int)+1) * 1818970431027042024194759021207801336523882500144583146729770538854513150998150587989186197138176823392776735353182633144448319870705711201538801664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1523875571405368429171333811322098948112543467467248823768432380559096359735316594265281988035158263932213474452974028967189660078174507418005168315309957553000047181823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))))) + ((q11EdgeS001G010082P03LogK : Rat) * L2.lo))) = N3.frac (1267706453503) 1099511627776 := root129_rdn_cert (1267706453503 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (606323477009014008064919673735933778841294166714861048909923512951504383666050195996395399046058941130925578451060877714816106623568570400512933888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267706453508 : Int)-1) * 606323477009014008064919673735933778841294166714861048909923512951504383666050195996395399046058941130925578451060877714816106623568570400512933888000000000000000000000 < (699074175570293399163709239803834599457949127000580794430061577306679923003010924067421593429513073072721966234338172137978985903417638844925070879725829386724343873743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328308389535247952073567374776708002783436555307034149999299801606534265247989482564154086887206298841585063877627785102801365069747126879486240372939137224739355885567 rfl
  have hInt119 : (699074175570293399163709239803834599457949127000580794430061577306679923003010924067421593429513073072721966234338172137978985903417638844925070879725829386724343873743 : Int) * 1099511627776 ≤ (1267706453508 : Int) * 606323477009014008064919673735933778841294166714861048909923512951504383666050195996395399046058941130925578451060877714816106623568570400512933888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278015087473766055991352298959225776057857611407826898910623711344970118418060713432241312158852642289340514573433092612014741553821443521026693515060862775260644114432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))))) + ((q11EdgeS001G010082P03LogUp - q11EdgeS001G010082P03LogDown) / q11EdgeS001G010082P03LogDown)) + ((q11EdgeS001G010082P03LogK : Rat) * L2.hi))) = N3.frac (1267706453508) 1099511627776 := root129_rup_cert (1267706453508 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082P03LogPositive.lo = N3.frac (1267706453503) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G010082P03LogPositive.hi = N3.frac (316926613377) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267706453503 : Int) * 1099511627776 = (1267706453503 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))))) + ((q11EdgeS001G010082P03LogK : Rat) * L2.lo))) = q11EdgeS001G010082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267706453508 : Int) * 274877906944 = (316926613377 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082P03LogY * q11EdgeS001G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P03LogY) * q11EdgeS001G010082P03LogP6) / ((1 : Rat) - (q11EdgeS001G010082P03LogY ^ 2))))) + ((q11EdgeS001G010082P03LogUp - q11EdgeS001G010082P03LogDown) / q11EdgeS001G010082P03LogDown)) + ((q11EdgeS001G010082P03LogK : Rat) * L2.hi))) = q11EdgeS001G010082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082P03LogValue : QI := ⟨((1267706453503 : Rat) / 1099511627776), ((316926613377 : Rat) / 274877906944)⟩
theorem q11EdgeS001G010082P03LogValue_exact : logI q11EdgeS001G010082P03LogArgument = q11EdgeS001G010082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082P03LogArgument q11EdgeS001G010082P03LogK q11EdgeS001G010082P03LogPositive q11EdgeS001G010082P03LogValue q11EdgeS001G010082P03LogK_exact q11EdgeS001G010082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P03LogArgument = N3.frac (19391570927852106873581459029615147942561) (6121861277094269060035444354543126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6121861277094269060035444354543126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6121861277094269060035444354543126562499 rfl
  have hInt7 : (0 : Int) * 6121861277094269060035444354543126562500 < (19391570927852106873581459029615147942561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19391570927852106873581459029615147942560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P03LogPositive.lo = N3.frac (1267706453503) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G010082P03LogPositive.hi = N3.frac (316926613377) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G010082P03LogValue.lo = N3.frac (1267706453503) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G010082P03LogValue.hi = N3.frac (316926613377) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1267706453503 : Int) * 1099511627776 = (1267706453503 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G010082P03LogPositive.lo = q11EdgeS001G010082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316926613377 : Int) * 274877906944 = (316926613377 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G010082P03LogPositive.hi = q11EdgeS001G010082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082P03AtanMagnitude : Rat := ((139080925374895446831 : Rat) / 6933045846875000000)
def q11EdgeS001G010082P03AtanReduced : Rat := ((6933045846875000000 : Rat) / 139080925374895446831)
def q11EdgeS001G010082P03AtanRatio : Rat := ((6933045846875000000 : Rat) / 139080925374895446831)
def q11EdgeS001G010082P03AtanDown : Rat := ((1712798795 : Rat) / 34359738368)
def q11EdgeS001G010082P03AtanUp : Rat := ((54809561441 : Rat) / 1099511627776)
def q11EdgeS001G010082P03AtanIndex : Nat := 0
theorem q11EdgeS001G010082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082P03AtanArgument = q11EdgeS001G010082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082P03AtanArgument = N3.frac (139080925374895446831) (6933045846875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6933045846875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6933045846874999999 rfl
  have hInt5 : (0 : Int) * 6933045846875000000 ≤ (139080925374895446831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139080925374895446831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082P03AtanMagnitude = N3.frac (139080925374895446831) (6933045846875000000) := rfl
  have hInt8 : (6933045846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6933045846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139080925374895446831 : Int) * 6933045846875000000 = (139080925374895446831 : Int) * 6933045846875000000 := rfl
  have hBridge11 : q11EdgeS001G010082P03AtanArgument = q11EdgeS001G010082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082P03AtanMagnitude = q11EdgeS001G010082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G010082P03AtanMagnitude = N3.frac (139080925374895446831) (6933045846875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6933045846875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6933045846874999999 rfl
  have hInt5 : (1 : Int) * 6933045846875000000 < (139080925374895446831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132147879528020446830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6933045846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6933045846875000000 * (139080925374895446831 : Int) = (6933045846875000000 : Int) * 1 * (139080925374895446831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082P03AtanMagnitude) = N3.frac (6933045846875000000) (139080925374895446831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082P03AtanReduced = N3.frac (6933045846875000000) (139080925374895446831) := rfl
  have hInt14 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6933045846875000000 : Int) * 139080925374895446831 = (6933045846875000000 : Int) * 139080925374895446831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082P03AtanMagnitude) = q11EdgeS001G010082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082P03AtanIndex_exact : atIdx q11EdgeS001G010082P03AtanReduced = q11EdgeS001G010082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G010082P03AtanReduced = N3.frac (6933045846875000000) (139080925374895446831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (139080925374895446831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139080925374895446830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6933045846875000000 : Int) * 8 < (1 : Int) * 139080925374895446831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83616558599895446830 rfl
  have hBridge13 : q11EdgeS001G010082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082P03AtanIndex]
theorem q11EdgeS001G010082P03AtanRatio_exact : (q11EdgeS001G010082P03AtanReduced - (q11EdgeS001G010082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082P03AtanReduced * ((q11EdgeS001G010082P03AtanIndex : Rat) / 4)) = q11EdgeS001G010082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G010082P03AtanReduced = N3.frac (6933045846875000000) (139080925374895446831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6933045846875000000 : Int) * 1 - (0 : Int) * 139080925374895446831) * (139080925374895446831 : Int) = (6933045846875000000 : Int) * 139080925374895446831 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082P03AtanReduced - ((q11EdgeS001G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (6933045846875000000) (139080925374895446831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6933045846875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 139080925374895446831 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082P03AtanReduced * ((q11EdgeS001G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082P03AtanReduced * ((q11EdgeS001G010082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6933045846875000000 : Int) * 1 * (139080925374895446831 : Int) = (6933045846875000000 : Int) * 139080925374895446831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P03AtanReduced - ((q11EdgeS001G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P03AtanReduced * ((q11EdgeS001G010082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6933045846875000000) (139080925374895446831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082P03AtanRatio = N3.frac (6933045846875000000) (139080925374895446831) := rfl
  have hInt35 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139080925374895446831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6933045846875000000 : Int) * 139080925374895446831 = (6933045846875000000 : Int) * 139080925374895446831 := rfl
  have hBridge38 : ((q11EdgeS001G010082P03AtanReduced - ((q11EdgeS001G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P03AtanReduced * ((q11EdgeS001G010082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082P03AtanDown_exact : rdn q11EdgeS001G010082P03AtanRatio = q11EdgeS001G010082P03AtanDown := by
  have hBridge1 : q11EdgeS001G010082P03AtanRatio = N3.frac (6933045846875000000) (139080925374895446831) := rfl
  have hInt2 : 0 < (139080925374895446831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54809561440 : Int) * 139080925374895446831 ≤ (6933045846875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75780666140052203360 rfl
  have hInt4 : (6933045846875000000 : Int) * 1099511627776 < ((54809561440 : Int)+1) * 139080925374895446831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63300259234843243470 rfl
  have hBridge5 : (rdn q11EdgeS001G010082P03AtanRatio) = N3.frac (54809561440) 1099511627776 := root129_rdn_cert (54809561440 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54809561440 : Int) * 34359738368 = (1712798795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082P03AtanRatio) = q11EdgeS001G010082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082P03AtanUp_exact : rup q11EdgeS001G010082P03AtanRatio = q11EdgeS001G010082P03AtanUp := by
  have hBridge1 : q11EdgeS001G010082P03AtanRatio = N3.frac (6933045846875000000) (139080925374895446831) := rfl
  have hInt2 : 0 < (139080925374895446831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54809561441 : Int)-1) * 139080925374895446831 < (6933045846875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75780666140052203359 rfl
  have hInt4 : (6933045846875000000 : Int) * 1099511627776 ≤ (54809561441 : Int) * 139080925374895446831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63300259234843243471 rfl
  have hBridge5 : (rup q11EdgeS001G010082P03AtanRatio) = N3.frac (54809561441) 1099511627776 := root129_rup_cert (54809561441 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P03AtanUp = N3.frac (54809561441) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54809561441 : Int) * 1099511627776 = (54809561441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082P03AtanRatio) = q11EdgeS001G010082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082P03AtanH0 : Rat := ((1588079992375481830172984752920017482350445990270746365652578203169254105443592078985022857486923426510085657 : Rat) / (693 * 2 ^ 350))
def q11EdgeS001G010082P03AtanH1 : Rat := ((448088624055279033328019021568139273915187908491129052999151694090726811757523734927071 : Rat) / (693 * 2 ^ 280))
def q11EdgeS001G010082P03AtanH2 : Rat := ((1138314530549282266735627482957074565314695324672289000802780063757 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS001G010082P03AtanH3 : Rat := ((137719715342112549725933194339283512072105999 : Rat) / (693 * 2 ^ 140))
def q11EdgeS001G010082P03AtanH4 : Rat := ((12960104710482143269439 : Rat) / (99 * 2 ^ 70))
def q11EdgeS001G010082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P03AtanP1 : Rat := ((2933679712153452025 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G010082P03AtanP2 : Rat := ((8606476653500761129039181123976600625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G010082P03AtanP3 : Rat := ((25248645951497517971415374850795858664105005418522515625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G010082P03AtanP4 : Rat := ((74071440387253660340862027039842419003492974407590280998373752530750390625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G010082P03AtanP5 : Rat := ((217301881914069899261816791685948588602419171031067305169426086782290551145330022210947265625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G010082P03AtanP6 : Rat := ((637494122384072004630300600063269441721163531140633416575596649366298551888921268916382338667502335078369140625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G010082P03AtanH6_exact : hsum (-q11EdgeS001G010082P03AtanDown ^ 2) 6 0 = q11EdgeS001G010082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge8 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (-2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082P03AtanH5_exact : hsum (-q11EdgeS001G010082P03AtanDown ^ 2) 5 1 = q11EdgeS001G010082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge8 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (-2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2933679712153452025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH6)) = q11EdgeS001G010082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P03AtanDown ^ 2) 5 0 q11EdgeS001G010082P03AtanH6 q11EdgeS001G010082P03AtanH5 q11EdgeS001G010082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_15a50e13baa07b3d : q11EdgeS001G010082P03AtanH4 = N3.frac (12960104710482143269439) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanH4_exact : hsum (-q11EdgeS001G010082P03AtanDown ^ 2) 4 2 = q11EdgeS001G010082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge8 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (-2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P03AtanH4 = N3.frac (12960104710482143269439) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_15a50e13baa07b3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2933679712153452025 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2933679712153452025 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH5) = N3.frac (-2933679712153452025) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2933679712153452025 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12960104710482143269439 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH5)) = N3.frac (12960104710482143269439) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12960104710482143269439 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12960104710482143269439 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH5)) = q11EdgeS001G010082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P03AtanDown ^ 2) 4 1 q11EdgeS001G010082P03AtanH5 q11EdgeS001G010082P03AtanH4 q11EdgeS001G010082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d4bc5ecb13f44412 : q11EdgeS001G010082P03AtanH3 = N3.frac (137719715342112549725933194339283512072105999) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanH3_exact : hsum (-q11EdgeS001G010082P03AtanDown ^ 2) 3 3 = q11EdgeS001G010082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge8 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (-2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P03AtanH3 = N3.frac (137719715342112549725933194339283512072105999) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_d4bc5ecb13f44412
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P03AtanH4 = N3.frac (12960104710482143269439) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_15a50e13baa07b3d
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2933679712153452025 : Int) * (12960104710482143269439 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-38020796256525851759866067532603535163975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH4) = N3.frac (-38020796256525851759866067532603535163975) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-38020796256525851759866067532603535163975 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137719715342112549725933194339283512072105999 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH4)) = N3.frac (137719715342112549725933194339283512072105999) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137719715342112549725933194339283512072105999 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137719715342112549725933194339283512072105999 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH4)) = q11EdgeS001G010082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P03AtanDown ^ 2) 3 2 q11EdgeS001G010082P03AtanH4 q11EdgeS001G010082P03AtanH3 q11EdgeS001G010082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_57f51b4500106175 : q11EdgeS001G010082P03AtanH2 = N3.frac (1138314530549282266735627482957074565314695324672289000802780063757) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanH2_exact : hsum (-q11EdgeS001G010082P03AtanDown ^ 2) 2 4 = q11EdgeS001G010082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge8 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (-2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P03AtanH2 = N3.frac (1138314530549282266735627482957074565314695324672289000802780063757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_57f51b4500106175
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P03AtanH3 = N3.frac (137719715342112549725933194339283512072105999) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_d4bc5ecb13f44412
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2933679712153452025 : Int) * (137719715342112549725933194339283512072105999 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-404025534862704095553232111033866927668126042356368899561197975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH3) = N3.frac (-404025534862704095553232111033866927668126042356368899561197975) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-404025534862704095553232111033866927668126042356368899561197975 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1138314530549282266735627482957074565314695324672289000802780063757 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH3)) = N3.frac (1138314530549282266735627482957074565314695324672289000802780063757) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1138314530549282266735627482957074565314695324672289000802780063757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1138314530549282266735627482957074565314695324672289000802780063757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH3)) = q11EdgeS001G010082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P03AtanDown ^ 2) 2 3 q11EdgeS001G010082P03AtanH3 q11EdgeS001G010082P03AtanH2 q11EdgeS001G010082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_944c4893b8261316 : q11EdgeS001G010082P03AtanH1 = N3.frac (448088624055279033328019021568139273915187908491129052999151694090726811757523734927071) (((693 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanH1_exact : hsum (-q11EdgeS001G010082P03AtanDown ^ 2) 1 5 = q11EdgeS001G010082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge8 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (-2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P03AtanH1 = N3.frac (448088624055279033328019021568139273915187908491129052999151694090726811757523734927071) (((693 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_944c4893b8261316
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P03AtanH2 = N3.frac (1138314530549282266735627482957074565314695324672289000802780063757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_57f51b4500106175
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2933679712153452025 : Int) * (1138314530549282266735627482957074565314695324672289000802780063757 : Int) * (((693 * 2 ^ 280 : Nat) : Int) : Int) = (-667890048864382054376678908093593519208071329915176410016972558960078124879428151585 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH2) = N3.frac (-667890048864382054376678908093593519208071329915176410016972558960078124879428151585) (((693 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 280 : Nat) : Int) + (-667890048864382054376678908093593519208071329915176410016972558960078124879428151585 : Int) * 3) * (((693 * 2 ^ 280 : Nat) : Int) : Int) = (448088624055279033328019021568139273915187908491129052999151694090726811757523734927071 : Int) * 3 * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH2)) = N3.frac (448088624055279033328019021568139273915187908491129052999151694090726811757523734927071) (((693 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (448088624055279033328019021568139273915187908491129052999151694090726811757523734927071 : Int) * ((693 * 2 ^ 280 : Nat) : Int) = (448088624055279033328019021568139273915187908491129052999151694090726811757523734927071 : Int) * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH2)) = q11EdgeS001G010082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P03AtanDown ^ 2) 1 4 q11EdgeS001G010082P03AtanH2 q11EdgeS001G010082P03AtanH1 q11EdgeS001G010082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d1a24449b39ee25 : q11EdgeS001G010082P03AtanH0 = N3.frac (1588079992375481830172984752920017482350445990270746365652578203169254105443592078985022857486923426510085657) (((693 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanH0_exact : hsum (-q11EdgeS001G010082P03AtanDown ^ 2) 0 6 = q11EdgeS001G010082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge8 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (-2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P03AtanH0 = N3.frac (1588079992375481830172984752920017482350445990270746365652578203169254105443592078985022857486923426510085657) (((693 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0d1a24449b39ee25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P03AtanH1 = N3.frac (448088624055279033328019021568139273915187908491129052999151694090726811757523734927071) (((693 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_944c4893b8261316
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2933679712153452025 : Int) * (448088624055279033328019021568139273915187908491129052999151694090726811757523734927071 : Int) * (((693 * 2 ^ 350 : Nat) : Int) : Int) = (-1314548505637727373314127524328767621573547222872453097570862525883447685727893007499999818393674272268775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH1) = N3.frac (-1314548505637727373314127524328767621573547222872453097570862525883447685727893007499999818393674272268775) (((693 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 350 : Nat) : Int) + (-1314548505637727373314127524328767621573547222872453097570862525883447685727893007499999818393674272268775 : Int) * 1) * (((693 * 2 ^ 350 : Nat) : Int) : Int) = (1588079992375481830172984752920017482350445990270746365652578203169254105443592078985022857486923426510085657 : Int) * 1 * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH1)) = N3.frac (1588079992375481830172984752920017482350445990270746365652578203169254105443592078985022857486923426510085657) (((693 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1588079992375481830172984752920017482350445990270746365652578203169254105443592078985022857486923426510085657 : Int) * ((693 * 2 ^ 350 : Nat) : Int) = (1588079992375481830172984752920017482350445990270746365652578203169254105443592078985022857486923426510085657 : Int) * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P03AtanDown ^ 2)) * q11EdgeS001G010082P03AtanH1)) = q11EdgeS001G010082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P03AtanDown ^ 2) 0 5 q11EdgeS001G010082P03AtanH1 q11EdgeS001G010082P03AtanH0 q11EdgeS001G010082P03AtanH1_exact hBridge33
theorem q11EdgeS001G010082P03AtanP0_exact : (q11EdgeS001G010082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b4c0976d2430bae : q11EdgeS001G010082P03AtanP1 = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanP1_exact : (q11EdgeS001G010082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G010082P03AtanP1 = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_1b4c0976d2430bae
  have hBridge2 : q11EdgeS001G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge10 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2933679712153452025 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P03AtanP0 * (q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2933679712153452025 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2933679712153452025 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P03AtanP0 * (q11EdgeS001G010082P03AtanDown ^ 2)) = q11EdgeS001G010082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03AtanDown ^ 2) 0 q11EdgeS001G010082P03AtanP0 q11EdgeS001G010082P03AtanP1 q11EdgeS001G010082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e0f942840acbb2a4 : q11EdgeS001G010082P03AtanP2 = N3.frac (8606476653500761129039181123976600625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanP2_exact : (q11EdgeS001G010082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G010082P03AtanP2 = N3.frac (8606476653500761129039181123976600625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_e0f942840acbb2a4
  have hBridge2 : q11EdgeS001G010082P03AtanP1 = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_1b4c0976d2430bae
  have hBridge3 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge10 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2933679712153452025 : Int) * (2933679712153452025 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (8606476653500761129039181123976600625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P03AtanP1 * (q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (8606476653500761129039181123976600625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8606476653500761129039181123976600625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (8606476653500761129039181123976600625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P03AtanP1 * (q11EdgeS001G010082P03AtanDown ^ 2)) = q11EdgeS001G010082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03AtanDown ^ 2) 1 q11EdgeS001G010082P03AtanP1 q11EdgeS001G010082P03AtanP2 q11EdgeS001G010082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9c6e558a16db7408 : q11EdgeS001G010082P03AtanP3 = N3.frac (25248645951497517971415374850795858664105005418522515625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanP3_exact : (q11EdgeS001G010082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G010082P03AtanP3 = N3.frac (25248645951497517971415374850795858664105005418522515625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9c6e558a16db7408
  have hBridge2 : q11EdgeS001G010082P03AtanP2 = N3.frac (8606476653500761129039181123976600625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_e0f942840acbb2a4
  have hBridge3 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge10 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8606476653500761129039181123976600625 : Int) * (2933679712153452025 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (25248645951497517971415374850795858664105005418522515625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P03AtanP2 * (q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (25248645951497517971415374850795858664105005418522515625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25248645951497517971415374850795858664105005418522515625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (25248645951497517971415374850795858664105005418522515625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P03AtanP2 * (q11EdgeS001G010082P03AtanDown ^ 2)) = q11EdgeS001G010082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03AtanDown ^ 2) 2 q11EdgeS001G010082P03AtanP2 q11EdgeS001G010082P03AtanP3 q11EdgeS001G010082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0057aabebc557554 : q11EdgeS001G010082P03AtanP4 = N3.frac (74071440387253660340862027039842419003492974407590280998373752530750390625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanP4_exact : (q11EdgeS001G010082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G010082P03AtanP4 = N3.frac (74071440387253660340862027039842419003492974407590280998373752530750390625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0057aabebc557554
  have hBridge2 : q11EdgeS001G010082P03AtanP3 = N3.frac (25248645951497517971415374850795858664105005418522515625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9c6e558a16db7408
  have hBridge3 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge10 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25248645951497517971415374850795858664105005418522515625 : Int) * (2933679712153452025 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (74071440387253660340862027039842419003492974407590280998373752530750390625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P03AtanP3 * (q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (74071440387253660340862027039842419003492974407590280998373752530750390625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74071440387253660340862027039842419003492974407590280998373752530750390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (74071440387253660340862027039842419003492974407590280998373752530750390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P03AtanP3 * (q11EdgeS001G010082P03AtanDown ^ 2)) = q11EdgeS001G010082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03AtanDown ^ 2) 3 q11EdgeS001G010082P03AtanP3 q11EdgeS001G010082P03AtanP4 q11EdgeS001G010082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4dbb01d8eb44e232 : q11EdgeS001G010082P03AtanP5 = N3.frac (217301881914069899261816791685948588602419171031067305169426086782290551145330022210947265625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanP5_exact : (q11EdgeS001G010082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G010082P03AtanP5 = N3.frac (217301881914069899261816791685948588602419171031067305169426086782290551145330022210947265625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4dbb01d8eb44e232
  have hBridge2 : q11EdgeS001G010082P03AtanP4 = N3.frac (74071440387253660340862027039842419003492974407590280998373752530750390625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0057aabebc557554
  have hBridge3 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge10 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74071440387253660340862027039842419003492974407590280998373752530750390625 : Int) * (2933679712153452025 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (217301881914069899261816791685948588602419171031067305169426086782290551145330022210947265625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P03AtanP4 * (q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (217301881914069899261816791685948588602419171031067305169426086782290551145330022210947265625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217301881914069899261816791685948588602419171031067305169426086782290551145330022210947265625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (217301881914069899261816791685948588602419171031067305169426086782290551145330022210947265625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P03AtanP4 * (q11EdgeS001G010082P03AtanDown ^ 2)) = q11EdgeS001G010082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03AtanDown ^ 2) 4 q11EdgeS001G010082P03AtanP4 q11EdgeS001G010082P03AtanP5 q11EdgeS001G010082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_382655731cb86fba : q11EdgeS001G010082P03AtanP6 = N3.frac (637494122384072004630300600063269441721163531140633416575596649366298551888921268916382338667502335078369140625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanP6_exact : (q11EdgeS001G010082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G010082P03AtanP6 = N3.frac (637494122384072004630300600063269441721163531140633416575596649366298551888921268916382338667502335078369140625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_382655731cb86fba
  have hBridge2 : q11EdgeS001G010082P03AtanP5 = N3.frac (217301881914069899261816791685948588602419171031067305169426086782290551145330022210947265625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4dbb01d8eb44e232
  have hBridge3 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1712798795 : Int) * (1712798795 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2933679712153452025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P03AtanDown ^ 2) = (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanDown) := pow_two q11EdgeS001G010082P03AtanDown
  have hBridge10 : (q11EdgeS001G010082P03AtanDown ^ 2) = N3.frac (2933679712153452025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217301881914069899261816791685948588602419171031067305169426086782290551145330022210947265625 : Int) * (2933679712153452025 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (637494122384072004630300600063269441721163531140633416575596649366298551888921268916382338667502335078369140625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P03AtanP5 * (q11EdgeS001G010082P03AtanDown ^ 2)) = N3.frac (637494122384072004630300600063269441721163531140633416575596649366298551888921268916382338667502335078369140625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (637494122384072004630300600063269441721163531140633416575596649366298551888921268916382338667502335078369140625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (637494122384072004630300600063269441721163531140633416575596649366298551888921268916382338667502335078369140625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P03AtanP5 * (q11EdgeS001G010082P03AtanDown ^ 2)) = q11EdgeS001G010082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P03AtanDown ^ 2) 5 q11EdgeS001G010082P03AtanP5 q11EdgeS001G010082P03AtanP6 q11EdgeS001G010082P03AtanP5_exact hBridge19
def q11EdgeS001G010082P03AtanSeries : QI := ⟨((41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Rat) / (9009 * 2 ^ 455)), ((41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Rat) / (9009 * 2 ^ 455))⟩
def q11EdgeS001G010082P03AtanShifted : QI := ⟨((41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Rat) / (9009 * 2 ^ 455)), ((41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Rat) / (9009 * 2 ^ 455))⟩
def q11EdgeS001G010082P03AtanPositive : QI := ⟨((121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601 : Rat) / (859165191650390625 * 2 ^ 455)), ((121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS001G010082P03AtanValue : QI := ⟨((418086149089 : Rat) / 274877906944), ((836172298179 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0874851bca91ce5d : q11EdgeS001G010082P03AtanSeries.lo = N3.frac (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9276629c06591d44 : q11EdgeS001G010082P03AtanSeries.hi = N3.frac (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanSeries_exact : atser q11EdgeS001G010082P03AtanRatio = q11EdgeS001G010082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082P03AtanRatio q11EdgeS001G010082P03AtanDown q11EdgeS001G010082P03AtanUp q11EdgeS001G010082P03AtanH0 q11EdgeS001G010082P03AtanP6 q11EdgeS001G010082P03AtanSeries
    q11EdgeS001G010082P03AtanDown_exact q11EdgeS001G010082P03AtanUp_exact q11EdgeS001G010082P03AtanH0_exact q11EdgeS001G010082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P03AtanDown = N3.frac (1712798795) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G010082P03AtanUp = N3.frac (54809561441) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P03AtanH0 = N3.frac (1588079992375481830172984752920017482350445990270746365652578203169254105443592078985022857486923426510085657) (((693 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0d1a24449b39ee25
  have hBridge7 : q11EdgeS001G010082P03AtanP6 = N3.frac (637494122384072004630300600063269441721163531140633416575596649366298551888921268916382338667502335078369140625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_382655731cb86fba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1712798795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1712798795 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1712798795 : Int) * (1588079992375481830172984752920017482350445990270746365652578203169254105443592078985022857486923426510085657 : Int) * (((693 * 2 ^ 385 : Nat) : Int) : Int) = (2720061497304334466264682926354778675148777659848316098840365335031563612852587453357091973351059173183745768656383315 : Int) * 34359738368 * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanH0) = N3.frac (2720061497304334466264682926354778675148777659848316098840365335031563612852587453357091973351059173183745768656383315) (((693 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1712798795 : Int) * (637494122384072004630300600063269441721163531140633416575596649366298551888921268916382338667502335078369140625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (1091899164639021056724013288276144823540331622135621891447414967440633673285589323249850625428979905181916894627685546875 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanP6) = N3.frac (1091899164639021056724013288276144823540331622135621891447414967440633673285589323249850625428979905181916894627685546875) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1091899164639021056724013288276144823540331622135621891447414967440633673285589323249850625428979905181916894627685546875 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (1091899164639021056724013288276144823540331622135621891447414967440633673285589323249850625428979905181916894627685546875 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanP6) / (13 : Rat)) = N3.frac (1091899164639021056724013288276144823540331622135621891447414967440633673285589323249850625428979905181916894627685546875) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((2720061497304334466264682926354778675148777659848316098840365335031563612852587453357091973351059173183745768656383315 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (1091899164639021056724013288276144823540331622135621891447414967440633673285589323249850625428979905181916894627685546875 : Int) * ((693 * 2 ^ 385 : Nat) : Int)) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Int) * ((693 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanH0) - ((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanP6) / (13 : Rat))) = N3.frac (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((2720061497304334466264682926354778675148777659848316098840365335031563612852587453357091973351059173183745768656383315 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (1091899164639021056724013288276144823540331622135621891447414967440633673285589323249850625428979905181916894627685546875 : Int) * ((693 * 2 ^ 385 : Nat) : Int)) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (41746663550196186178095482311412783322666132650413902614614154073391985480678956487921431741801392168458061342544613103278541226480991601655 : Int) * ((693 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanH0) + ((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanP6) / (13 : Rat))) = N3.frac (41746663550196186178095482311412783322666132650413902614614154073391985480678956487921431741801392168458061342544613103278541226480991601655) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54809561441 : Int) * 34359738368 - (1712798795 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G010082P03AtanUp - q11EdgeS001G010082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((41746663550196186178095482311412783322666132650413902614614154073391985480678956487921431741801392168458061342544613103278541226480991601655 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 455 : Nat) : Int)) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanH0) + ((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P03AtanUp - q11EdgeS001G010082P03AtanDown)) = N3.frac (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082P03AtanSeries.lo = N3.frac (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0874851bca91ce5d
  have hBridge52 : q11EdgeS001G010082P03AtanSeries.hi = N3.frac (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9276629c06591d44
  have hInt53 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanH0) - ((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanP6) / (13 : Rat))) = q11EdgeS001G010082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanH0) + ((q11EdgeS001G010082P03AtanDown * q11EdgeS001G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P03AtanUp - q11EdgeS001G010082P03AtanDown)) = q11EdgeS001G010082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_44b8f9eac89f06b4 : q11EdgeS001G010082P03AtanShifted.lo = N3.frac (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa9010ad17c9dd69 : q11EdgeS001G010082P03AtanShifted.hi = N3.frac (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanShifted_exact : atanS q11EdgeS001G010082P03AtanReduced = q11EdgeS001G010082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082P03AtanReduced q11EdgeS001G010082P03AtanRatio q11EdgeS001G010082P03AtanIndex q11EdgeS001G010082P03AtanSeries q11EdgeS001G010082P03AtanShifted
    q11EdgeS001G010082P03AtanIndex_exact q11EdgeS001G010082P03AtanRatio_exact q11EdgeS001G010082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P03AtanSeries.lo = N3.frac (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0874851bca91ce5d
  have hBridge5 : q11EdgeS001G010082P03AtanSeries.hi = N3.frac (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9276629c06591d44
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) + (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Int) * 1) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Int) * 1 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082P03AtanSeries.lo) = N3.frac (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) + (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Int) * 1) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Int) * 1 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082P03AtanSeries.hi) = N3.frac (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082P03AtanShifted.lo = N3.frac (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_44b8f9eac89f06b4
  have hBridge17 : q11EdgeS001G010082P03AtanShifted.hi = N3.frac (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fa9010ad17c9dd69
  have hInt18 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082P03AtanSeries.lo) = q11EdgeS001G010082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082P03AtanSeries.hi) = q11EdgeS001G010082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_567d71e9a51a7685 : q11EdgeS001G010082P03AtanPositive.lo = N3.frac (121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60394f830f46fa18 : q11EdgeS001G010082P03AtanPositive.hi = N3.frac (121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P03AtanPositive_exact : atanP q11EdgeS001G010082P03AtanMagnitude = q11EdgeS001G010082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082P03AtanMagnitude q11EdgeS001G010082P03AtanReduced q11EdgeS001G010082P03AtanShifted q11EdgeS001G010082P03AtanPositive
    q11EdgeS001G010082P03AtanReduced_exact q11EdgeS001G010082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P03AtanMagnitude = N3.frac (139080925374895446831) (6933045846875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6933045846875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6933045846874999999 rfl
  have hInt7 : (1 : Int) * 6933045846875000000 < (139080925374895446831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132147879528020446830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082P03AtanShifted.lo = N3.frac (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_44b8f9eac89f06b4
  have hBridge24 : q11EdgeS001G010082P03AtanShifted.hi = N3.frac (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fa9010ad17c9dd69
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) - (41746663550958484190617895063791382363954738640534107131583780889972516808247228074897166642862400756855039902697182604607620962156261016567 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601 : Int) * 100000000000000000000 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P03AtanShifted.hi) = N3.frac (121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) - (41746663550196184664723240121729598703183715099677177187714525793420043934561811615203160567974590144165094497978464521141725272508823632905 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007 : Int) * 200000000000000000000 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P03AtanShifted.lo) = N3.frac (121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082P03AtanPositive.lo = N3.frac (121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_567d71e9a51a7685
  have hBridge46 : q11EdgeS001G010082P03AtanPositive.hi = N3.frac (121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_60394f830f46fa18
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P03AtanShifted.hi) = q11EdgeS001G010082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P03AtanShifted.lo) = q11EdgeS001G010082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082P03AtanValue_exact : atanI q11EdgeS001G010082P03AtanArgument = q11EdgeS001G010082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082P03AtanArgument q11EdgeS001G010082P03AtanMagnitude q11EdgeS001G010082P03AtanPositive q11EdgeS001G010082P03AtanValue
    q11EdgeS001G010082P03AtanMagnitude_exact q11EdgeS001G010082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P03AtanArgument = N3.frac (139080925374895446831) (6933045846875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6933045846875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6933045846874999999 rfl
  have hInt7 : (0 : Int) * 6933045846875000000 ≤ (139080925374895446831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139080925374895446831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P03AtanPositive.lo = N3.frac (121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_567d71e9a51a7685
  have hBridge10 : q11EdgeS001G010082P03AtanPositive.hi = N3.frac (121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_60394f830f46fa18
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1672344596356 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31105666545913170286384387814657710693396049648841974785911384229412697383175282784761192772963354392395837022704199595345523570162552611634255310803173376 rfl
  have hInt13 : (121576782422549441769848874818762562413731365937941747805564255402262956193352001027331556296662544432836437275408607164836450567308411527755018014260380601 : Int) * 1099511627776 < ((1672344596356 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48827073531956977137429799017166420776232307509752366096363337504210097375291537176733621385731664676658234719859911696197606630913978588365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS001G010082P03AtanPositive.lo) = N3.frac (1672344596356) 1099511627776 := root129_rdn_cert (1672344596356 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1672344596358 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31105825673929278693382481316072404811630985530154947541971071753204343983483892893723538585213018382222080591768605021714277721179596563114070347121426431 rfl
  have hInt17 : (121576782422622140318173977871384062624114275024114354366067652991789035738652868240630522595406795285715691112734857956313035746277220909406329551496232007 : Int) * 1099511627776 ≤ (1672344596358 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48826914403940868730431705515751726657997371628439393340303649980418450774982927067771275573482000686831991150795506269828852479896934636885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS001G010082P03AtanPositive.hi) = N3.frac (1672344596358) 1099511627776 := root129_rup_cert (1672344596358 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082P03AtanValue.lo = N3.frac (418086149089) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G010082P03AtanValue.hi = N3.frac (836172298179) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672344596356 : Int) * 274877906944 = (418086149089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082P03AtanPositive.lo) = q11EdgeS001G010082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672344596358 : Int) * 549755813888 = (836172298179 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082P03AtanPositive.hi) = q11EdgeS001G010082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082P03 : EV := ⟨⟨((-339776202915 : Rat) / 549755813888), ((-679552405825 : Rat) / 1099511627776)⟩, ⟨((1267706453503 : Rat) / 2199023255552), ((316926613377 : Rat) / 549755813888)⟩, ⟨((418086149089 : Rat) / 274877906944), ((836172298179 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G010082P03AtU_exact : edge q11EdgeS001G010082P03U q11EdgeS001G010082Y = q11EdgeS001G010082P03 := by
  refine q11Edge082_exact q11EdgeS001G010082P03U q11EdgeS001G010082Y q11EdgeS001G010082P03LogArgument q11EdgeS001G010082P03AtanArgument q11EdgeS001G010082P03LogValue q11EdgeS001G010082P03AtanValue q11EdgeS001G010082P03
    q11EdgeS001G010082P03LogArgument_exact q11EdgeS001G010082P03AtanArgument_exact q11EdgeS001G010082P03LogValue_exact q11EdgeS001G010082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P03U = N3.frac (139080925374895446831) (78242324077792251250) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (78242324077792251250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78242324077792251249 rfl
  have hInt18 : (0 : Int) * 78242324077792251250 ≤ (139080925374895446831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139080925374895446831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082P03LogValue.lo = N3.frac (1267706453503) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G010082P03LogValue.hi = N3.frac (316926613377) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1267706453503 : Int) * (2199023255552 : Int) = (1267706453503 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.lo) = N3.frac (1267706453503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316926613377 : Int) * (549755813888 : Int) = (316926613377 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.hi) = N3.frac (316926613377) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082P03AtanValue.lo = N3.frac (418086149089) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G010082P03AtanValue.hi = N3.frac (836172298179) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1267706453503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931316802049 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.lo) - (1 : Rat)) = N3.frac (-931316802049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78242324077792251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139080925374895446831 : Int) * (-931316802049 : Int) * (172056690215501352448494141440000 : Int) = (-129528402646163243970377831356719 : Int) * 78242324077792251250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129528402646163243970377831356719) (172056690215501352448494141440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (418086149089 : Int) * (537677156923441726401544192 : Int) = (72465260989436337868671875 : Int) * 62593859262233801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082P03AtanValue.lo) = N3.frac (72465260989436337868671875) (537677156923441726401544192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129528402646163243970377831356719 : Int) * 537677156923441726401544192 + (72465260989436337868671875 : Int) * 172056690215501352448494141440000) * (172056690215501352448494141440000 : Int) = (-106339519129543615852402831356719 : Int) * 172056690215501352448494141440000 * 537677156923441726401544192 := rfl
  have hBridge57 : ((q11EdgeS001G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P03AtanValue.lo)) = N3.frac (-106339519129543615852402831356719) (172056690215501352448494141440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316926613377 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232829200511 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.hi) - (1 : Rat)) = N3.frac (-232829200511) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78242324077792251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139080925374895446831 : Int) * (-232829200511 : Int) * (43014172553875338112123535360000 : Int) = (-32382100661366959835875838530641 : Int) * 78242324077792251250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.hi) - (1 : Rat))) = N3.frac (-32382100661366959835875838530641) (43014172553875338112123535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (836172298179 : Int) * (1075354313846883452803088384 : Int) = (144930521979046001883515625 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082P03AtanValue.hi) = N3.frac (144930521979046001883515625) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32382100661366959835875838530641 : Int) * 1075354313846883452803088384 + (144930521979046001883515625 : Int) * 43014172553875338112123535360000) * (43014172553875338112123535360000 : Int) = (-26584879782205119760535213530641 : Int) * 43014172553875338112123535360000 * 1075354313846883452803088384 := rfl
  have hBridge77 : ((q11EdgeS001G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P03AtanValue.hi)) = N3.frac (-26584879782205119760535213530641) (43014172553875338112123535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172056690215501352448494141440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-679552405830 : Int) * 172056690215501352448494141440000 ≤ (-106339519129543615852402831356719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49373538128680110314978390573056 rfl
  have hInt80 : (-106339519129543615852402831356719 : Int) * 1099511627776 < ((-679552405830 : Int)+1) * 172056690215501352448494141440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122683152086821242133515750866943 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P03AtanValue.lo))) = N3.frac (-679552405830) 1099511627776 := root129_rdn_cert (-679552405830 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43014172553875338112123535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-679552405825 : Int)-1) * 43014172553875338112123535360000 < (-26584879782205119760535213530641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39061027155641437561755044675583 rfl
  have hInt84 : (-26584879782205119760535213530641 : Int) * 1099511627776 ≤ (-679552405825 : Int) * 43014172553875338112123535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3953145398233900550368490684416 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P03AtanValue.hi))) = N3.frac (-679552405825) 1099511627776 := root129_rup_cert (-679552405825 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082P03.g.lo = N3.frac (-339776202915) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-679552405830 : Int) * 549755813888 = (-339776202915 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P03AtanValue.lo))) = q11EdgeS001G010082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082P03.g.hi = N3.frac (-679552405825) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-679552405825 : Int) * 1099511627776 = (-679552405825 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P03AtanValue.hi))) = q11EdgeS001G010082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082P03.l.lo = N3.frac (1267706453503) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1267706453503 : Int) * 2199023255552 = (1267706453503 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.lo) = q11EdgeS001G010082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082P03.l.hi = N3.frac (316926613377) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316926613377 : Int) * 549755813888 = (316926613377 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P03LogValue.hi) = q11EdgeS001G010082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082P03.a.lo = N3.frac (418086149089) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (418086149089 : Int) * 274877906944 = (418086149089 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G010082P03AtanValue.lo = q11EdgeS001G010082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082P03.a.hi = N3.frac (836172298179) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836172298179 : Int) * 549755813888 = (836172298179 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G010082P03AtanValue.hi = q11EdgeS001G010082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082P03_exact : edge (q11EdgeS001G010082X - pinnedEdge 3) q11EdgeS001G010082Y = q11EdgeS001G010082P03 := by
  rw [q11EdgeS001G010082P03U_exact]
  exact q11EdgeS001G010082P03AtU_exact

end Li2Lean.P0.Q11Data
end
