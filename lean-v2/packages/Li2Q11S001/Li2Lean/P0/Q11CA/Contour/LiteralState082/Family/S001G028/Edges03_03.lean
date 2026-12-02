/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G028.Coordinates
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
def q11EdgeS001G028082P03U : Rat := ((2224070310447059950239 : Rat) / 1253456771869117711250)
def q11EdgeS001G028082P03LogArgument : Rat := ((4969148317510631861390793457287697156157121 : Rat) / 1571153878944549401680036343508438376562500)
def q11EdgeS001G028082P03AtanArgument : Rat := ((741356770149019983413 : Rat) / 50176988637500000000)
theorem q11EdgeS001G028082P03U_exact : q11EdgeS001G028082X - pinnedEdge 3 = q11EdgeS001G028082P03U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253456771869117711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 32 - (20 : Int) * 5013827087476470845000) * (1253456771869117711250 : Int) = (2224070310447059950239 : Int) * 5013827087476470845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G028082X - pinnedEdge 3) = N3.frac (2224070310447059950239) (1253456771869117711250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082P03U = N3.frac (2224070310447059950239) (1253456771869117711250) := rfl
  have hInt9 : (1253456771869117711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253456771869117711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2224070310447059950239 : Int) * 1253456771869117711250 = (2224070310447059950239 : Int) * 1253456771869117711250 := rfl
  have hBridge12 : (q11EdgeS001G028082X - pinnedEdge 3) = q11EdgeS001G028082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082P03LogArgument_exact : q11EdgeS001G028082P03U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082P03LogArgument := by
  have hBridge1 : q11EdgeS001G028082P03U = N3.frac (2224070310447059950239) (1253456771869117711250) := rfl
  have hInt2 : (1253456771869117711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253456771869117711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1571153878944549401680036343508438376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224070310447059950239 : Int) * (2224070310447059950239 : Int) * (1571153878944549401680036343508438376562500 : Int) = (4946488745812081624433137207287697156157121 : Int) * 1253456771869117711250 * 1253456771869117711250 := rfl
  have hBridge6 : (q11EdgeS001G028082P03U * q11EdgeS001G028082P03U) = N3.frac (4946488745812081624433137207287697156157121) (1571153878944549401680036343508438376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03U ^ 2) = (q11EdgeS001G028082P03U * q11EdgeS001G028082P03U) := pow_two q11EdgeS001G028082P03U
  have hBridge8 : (q11EdgeS001G028082P03U ^ 2) = N3.frac (4946488745812081624433137207287697156157121) (1571153878944549401680036343508438376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt10 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120424772730000000 : Int) * (120424772730000000 : Int) * (1005538482524511617075223259845400561 : Int) = (14502125887072151652900000000000000 : Int) * 1002765417495294169 * 1002765417495294169 := rfl
  have hBridge14 : (q11EdgeS001G028082Y * q11EdgeS001G028082Y) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G028082Y ^ 2) = (q11EdgeS001G028082Y * q11EdgeS001G028082Y) := pow_two q11EdgeS001G028082Y
  have hBridge16 : (q11EdgeS001G028082Y ^ 2) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := hBridge15.trans hBridge14
  have hInt17 : (1571153878944549401680036343508438376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1571153878944549401680036343508438376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4946488745812081624433137207287697156157121 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 1571153878944549401680036343508438376562500) * (1571153878944549401680036343508438376562500 : Int) = (4969148317510631861390793457287697156157121 : Int) * 1571153878944549401680036343508438376562500 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082P03U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (4969148317510631861390793457287697156157121) (1571153878944549401680036343508438376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082P03LogArgument = N3.frac (4969148317510631861390793457287697156157121) (1571153878944549401680036343508438376562500) := rfl
  have hInt23 : (1571153878944549401680036343508438376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1571153878944549401680036343508438376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4969148317510631861390793457287697156157121 : Int) * 1571153878944549401680036343508438376562500 = (4969148317510631861390793457287697156157121 : Int) * 1571153878944549401680036343508438376562500 := rfl
  have hBridge26 : ((q11EdgeS001G028082P03U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082P03AtanArgument_exact : q11EdgeS001G028082P03U / q11EdgeS001G028082Y = q11EdgeS001G028082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G028082P03U = N3.frac (2224070310447059950239) (1253456771869117711250) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (1253456771869117711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50176988637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2224070310447059950239 : Int) * 1002765417495294169 * (50176988637500000000 : Int) = (741356770149019983413 : Int) * 1253456771869117711250 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082P03U / q11EdgeS001G028082Y) = N3.frac (741356770149019983413) (50176988637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082P03AtanArgument = N3.frac (741356770149019983413) (50176988637500000000) := rfl
  have hInt10 : (50176988637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50176988637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (741356770149019983413 : Int) * 50176988637500000000 = (741356770149019983413 : Int) * 50176988637500000000 := rfl
  have hBridge13 : (q11EdgeS001G028082P03U / q11EdgeS001G028082Y) = q11EdgeS001G028082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082P03LogK : Int := 2
def q11EdgeS001G028082P03LogDown : Rat := ((869366843767 : Rat) / 1099511627776)
def q11EdgeS001G028082P03LogUp : Rat := ((108670855471 : Rat) / 137438953472)
def q11EdgeS001G028082P03LogY : Rat := ((-230144784009 : Rat) / 1968878471543)
theorem q11EdgeS001G028082P03LogK_exact : logRed q11EdgeS001G028082P03LogArgument = q11EdgeS001G028082P03LogK := by
  have hBridge1 : q11EdgeS001G028082P03LogArgument = N3.frac (4969148317510631861390793457287697156157121) (1571153878944549401680036343508438376562500) := rfl
  have hInt2 : (1571153878944549401680036343508438376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (477311322784200246607816946019125260131781 : Int) * 4969148317510631861390793457287697156157121 + (-1509610731531403103980797847201131194267921 : Int) * 1571153878944549401680036343508438376562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082P03LogArgument.num = (4969148317510631861390793457287697156157121 : Int) ∧ q11EdgeS001G028082P03LogArgument.den = (1571153878944549401680036343508438376562500 : Nat) := N3.canonical hInt2 (477311322784200246607816946019125260131781) (-1509610731531403103980797847201131194267921) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4969148317510631861390793457287697156157121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4969148317510631861390793457287697156157121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4969148317510631861390793457287697156157121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1571153878944549401680036343508438376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1571153878944549401680036343508438376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1571153878944549401680036343508438376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1571153878944549401680036343508438376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3142307757889098803360072687016876753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4969148317510631861390793457287697156157121 : Int) * 1 * (3142307757889098803360072687016876753125000 : Int) = (4969148317510631861390793457287697156157121 : Int) * 1571153878944549401680036343508438376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082P03LogArgument / pow2z (1 : Int)) = N3.frac (4969148317510631861390793457287697156157121) (3142307757889098803360072687016876753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3142307757889098803360072687016876753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142307757889098803360072687016876753124999 rfl
  have hInt41 : (4 : Int) * 3142307757889098803360072687016876753125000 < (4969148317510631861390793457287697156157121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2338213920975500370732089623795584455971362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G028082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G028082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4969148317510631861390793457287697156157121 : Int) - (Nat.log2 1571153878944549401680036343508438376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G028082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G028082P03LogDown_exact : rdn (q11EdgeS001G028082P03LogArgument / pow2z q11EdgeS001G028082P03LogK) = q11EdgeS001G028082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P03LogArgument = N3.frac (4969148317510631861390793457287697156157121) (1571153878944549401680036343508438376562500) := rfl
  have hInt10 : (1571153878944549401680036343508438376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4969148317510631861390793457287697156157121 : Int) * 1 * (6284615515778197606720145374033753506250000 : Int) = (4969148317510631861390793457287697156157121 : Int) * 1571153878944549401680036343508438376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P03LogArgument / pow2z q11EdgeS001G028082P03LogK) = N3.frac (4969148317510631861390793457287697156157121) (6284615515778197606720145374033753506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6284615515778197606720145374033753506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869366843767 : Int) * 6284615515778197606720145374033753506250000 ≤ (4969148317510631861390793457287697156157121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5278079917754188803476667052209963480042896 rfl
  have hInt18 : (4969148317510631861390793457287697156157121 : Int) * 1099511627776 < ((869366843767 : Int)+1) * 6284615515778197606720145374033753506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006535598024008803243478321823790026207103 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082P03LogArgument / pow2z q11EdgeS001G028082P03LogK)) = N3.frac (869366843767) 1099511627776 := root129_rdn_cert (869366843767 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P03LogDown = N3.frac (869366843767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869366843767 : Int) * 1099511627776 = (869366843767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082P03LogArgument / pow2z q11EdgeS001G028082P03LogK)) = q11EdgeS001G028082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P03LogUp_exact : rup (q11EdgeS001G028082P03LogArgument / pow2z q11EdgeS001G028082P03LogK) = q11EdgeS001G028082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P03LogArgument = N3.frac (4969148317510631861390793457287697156157121) (1571153878944549401680036343508438376562500) := rfl
  have hInt10 : (1571153878944549401680036343508438376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4969148317510631861390793457287697156157121 : Int) * 1 * (6284615515778197606720145374033753506250000 : Int) = (4969148317510631861390793457287697156157121 : Int) * 1571153878944549401680036343508438376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P03LogArgument / pow2z q11EdgeS001G028082P03LogK) = N3.frac (4969148317510631861390793457287697156157121) (6284615515778197606720145374033753506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6284615515778197606720145374033753506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869366843768 : Int)-1) * 6284615515778197606720145374033753506250000 < (4969148317510631861390793457287697156157121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5278079917754188803476667052209963480042895 rfl
  have hInt18 : (4969148317510631861390793457287697156157121 : Int) * 1099511627776 ≤ (869366843768 : Int) * 6284615515778197606720145374033753506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006535598024008803243478321823790026207104 rfl
  have hBridge19 : (rup (q11EdgeS001G028082P03LogArgument / pow2z q11EdgeS001G028082P03LogK)) = N3.frac (869366843768) 1099511627776 := root129_rup_cert (869366843768 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P03LogUp = N3.frac (108670855471) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869366843768 : Int) * 137438953472 = (108670855471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082P03LogArgument / pow2z q11EdgeS001G028082P03LogK)) = q11EdgeS001G028082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P03LogY_exact : logCoordinate q11EdgeS001G028082P03LogDown = q11EdgeS001G028082P03LogY := by
  have hBridge1 : q11EdgeS001G028082P03LogDown = N3.frac (869366843767) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((869366843767 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-230144784009 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082P03LogDown - (1 : Rat)) = N3.frac (-230144784009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((869366843767 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1968878471543 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082P03LogDown + (1 : Rat)) = N3.frac (1968878471543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-230144784009 : Int) * 1099511627776 * (1968878471543 : Int) = (-230144784009 : Int) * 1099511627776 * (1968878471543 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082P03LogDown - (1 : Rat)) / (q11EdgeS001G028082P03LogDown + (1 : Rat))) = N3.frac (-230144784009) (1968878471543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082P03LogDown = ((q11EdgeS001G028082P03LogDown - (1 : Rat)) / (q11EdgeS001G028082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082P03LogDown = N3.frac (-230144784009) (1968878471543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt23 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-230144784009 : Int) * 1968878471543 = (-230144784009 : Int) * 1968878471543 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082P03LogDown = q11EdgeS001G028082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082P03LogH0 : Rat := ((48366160005535824587768601407054217088537764999520464913522870295866648416230745017226541293213469993167354161048841658998484 : Rat) / 48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695)
def q11EdgeS001G028082P03LogH1 : Rat := ((12522605565048732950345068269651796906267139127037954311145706321758306751533675130699774883781870807 : Rat) / 37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165)
def q11EdgeS001G028082P03LogH2 : Rat := ((647096849539713226593842643150972417452900690011615792267976800190064162464 : Rat) / 3203879333680333348869083838969164458679142950933176265134937466576289802695)
def q11EdgeS001G028082P03LogH3 : Rat := ((167074577473352847331649598104318237505682969235095 : Rat) / 1157087937723659854379898386090877843286080212301677)
def q11EdgeS001G028082P03LogH4 : Rat := ((43118006387219441827818068 : Rat) / 383771761134844486219284051)
def q11EdgeS001G028082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P03LogP1 : Rat := ((52966621606549262112081 : Rat) / 3876482435705499860800849)
def q11EdgeS001G028082P03LogP2 : Rat := ((2805463004411371136142515065311939681006150561 : Rat) / 15027116074333244862076602416764647315403639120801)
def q11EdgeS001G028082P03LogP3 : Rat := ((148595897385829938266859003483942683857541719771447932622286343027441 : Rat) / 58252351521460606343074251617621171975984417289694113911544317574114360049)
def q11EdgeS001G028082P03LogP4 : Rat := ((7870622669120877022891772786141764653733917976397512479457862581787621899072659911400614721 : Rat) / 225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601)
def q11EdgeS001G028082P03LogP5 : Rat := ((416880292723254268777002259587183807594224632044482605949810766603192776910295228635948742801218781898578200544401 : Rat) / 875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249)
def q11EdgeS001G028082P03LogP6 : Rat := ((22080740719900100681301819253453406017914171285782659698206738691262953684826724583591304795517409695556487890122250122489968077279008481 : Rat) / 3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401)
theorem q11EdgeS001G028082P03LogH6_exact : hsum (q11EdgeS001G028082P03LogY ^ 2) 6 0 = q11EdgeS001G028082P03LogH6 := by
  have hBridge1 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt2 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge6 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge8 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082P03LogH5_exact : hsum (q11EdgeS001G028082P03LogY ^ 2) 5 1 = q11EdgeS001G028082P03LogH5 := by
  have hBridge1 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt2 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge6 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge8 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52966621606549262112081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3876482435705499860800849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH6)) = q11EdgeS001G028082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 5 0 q11EdgeS001G028082P03LogH6 q11EdgeS001G028082P03LogH5 q11EdgeS001G028082P03LogH6_exact hBridge32
theorem q11EdgeS001G028082P03LogH4_exact : hsum (q11EdgeS001G028082P03LogY ^ 2) 4 2 = q11EdgeS001G028082P03LogH4 := by
  have hBridge1 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt2 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge6 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge8 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P03LogH4 = N3.frac (43118006387219441827818068) (383771761134844486219284051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42641306792760498468809339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52966621606549262112081 : Int) * (1 : Int) * (42641306792760498468809339 : Int) = (52966621606549262112081 : Int) * 3876482435705499860800849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH5) = N3.frac (52966621606549262112081) (42641306792760498468809339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42641306792760498468809339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383771761134844486219284051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42641306792760498468809339 + (52966621606549262112081 : Int) * 9) * (383771761134844486219284051 : Int) = (43118006387219441827818068 : Int) * 9 * 42641306792760498468809339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH5)) = N3.frac (43118006387219441827818068) (383771761134844486219284051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383771761134844486219284051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383771761134844486219284051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43118006387219441827818068 : Int) * 383771761134844486219284051 = (43118006387219441827818068 : Int) * 383771761134844486219284051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH5)) = q11EdgeS001G028082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 4 1 q11EdgeS001G028082P03LogH5 q11EdgeS001G028082P03LogH4 q11EdgeS001G028082P03LogH5_exact hBridge32
theorem q11EdgeS001G028082P03LogH3_exact : hsum (q11EdgeS001G028082P03LogY ^ 2) 3 3 = q11EdgeS001G028082P03LogH3 := by
  have hBridge1 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt2 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge6 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge8 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P03LogH3 = N3.frac (167074577473352847331649598104318237505682969235095) (1157087937723659854379898386090877843286080212301677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P03LogH4 = N3.frac (43118006387219441827818068) (383771761134844486219284051) := rfl
  have hInt19 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383771761134844486219284051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165298276817665693482842626584411120469440030328811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52966621606549262112081 : Int) * (43118006387219441827818068 : Int) * (165298276817665693482842626584411120469440030328811 : Int) = (253757236526736264115281645701016719463276986612 : Int) * 3876482435705499860800849 * 383771761134844486219284051 := rfl
  have hBridge23 : ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH4) = N3.frac (253757236526736264115281645701016719463276986612) (165298276817665693482842626584411120469440030328811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165298276817665693482842626584411120469440030328811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1157087937723659854379898386090877843286080212301677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165298276817665693482842626584411120469440030328811 + (253757236526736264115281645701016719463276986612 : Int) * 7) * (1157087937723659854379898386090877843286080212301677 : Int) = (167074577473352847331649598104318237505682969235095 : Int) * 7 * 165298276817665693482842626584411120469440030328811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH4)) = N3.frac (167074577473352847331649598104318237505682969235095) (1157087937723659854379898386090877843286080212301677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1157087937723659854379898386090877843286080212301677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1157087937723659854379898386090877843286080212301677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167074577473352847331649598104318237505682969235095 : Int) * 1157087937723659854379898386090877843286080212301677 = (167074577473352847331649598104318237505682969235095 : Int) * 1157087937723659854379898386090877843286080212301677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH4)) = q11EdgeS001G028082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 3 2 q11EdgeS001G028082P03LogH4 q11EdgeS001G028082P03LogH3 q11EdgeS001G028082P03LogH4_exact hBridge32
theorem q11EdgeS001G028082P03LogH2_exact : hsum (q11EdgeS001G028082P03LogY ^ 2) 2 4 = q11EdgeS001G028082P03LogH2 := by
  have hBridge1 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt2 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge6 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge8 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P03LogH2 = N3.frac (647096849539713226593842643150972417452900690011615792267976800190064162464) (3203879333680333348869083838969164458679142950933176265134937466576289802695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P03LogH3 = N3.frac (167074577473352847331649598104318237505682969235095) (1157087937723659854379898386090877843286080212301677) := rfl
  have hInt19 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1157087937723659854379898386090877843286080212301677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (640775866736066669773816767793832891735828590186635253026987493315257960539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52966621606549262112081 : Int) * (167074577473352847331649598104318237505682969235095 : Int) * (640775866736066669773816767793832891735828590186635253026987493315257960539 : Int) = (1264196560729311364005175071427905143414419964996107848197861374961240385 : Int) * 3876482435705499860800849 * 1157087937723659854379898386090877843286080212301677 := rfl
  have hBridge23 : ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH3) = N3.frac (1264196560729311364005175071427905143414419964996107848197861374961240385) (640775866736066669773816767793832891735828590186635253026987493315257960539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (640775866736066669773816767793832891735828590186635253026987493315257960539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3203879333680333348869083838969164458679142950933176265134937466576289802695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 640775866736066669773816767793832891735828590186635253026987493315257960539 + (1264196560729311364005175071427905143414419964996107848197861374961240385 : Int) * 5) * (3203879333680333348869083838969164458679142950933176265134937466576289802695 : Int) = (647096849539713226593842643150972417452900690011615792267976800190064162464 : Int) * 5 * 640775866736066669773816767793832891735828590186635253026987493315257960539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH3)) = N3.frac (647096849539713226593842643150972417452900690011615792267976800190064162464) (3203879333680333348869083838969164458679142950933176265134937466576289802695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3203879333680333348869083838969164458679142950933176265134937466576289802695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3203879333680333348869083838969164458679142950933176265134937466576289802695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (647096849539713226593842643150972417452900690011615792267976800190064162464 : Int) * 3203879333680333348869083838969164458679142950933176265134937466576289802695 = (647096849539713226593842643150972417452900690011615792267976800190064162464 : Int) * 3203879333680333348869083838969164458679142950933176265134937466576289802695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH3)) = q11EdgeS001G028082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 2 3 q11EdgeS001G028082P03LogH3 q11EdgeS001G028082P03LogH2 q11EdgeS001G028082P03LogH3_exact hBridge32
theorem q11EdgeS001G028082P03LogH1_exact : hsum (q11EdgeS001G028082P03LogY ^ 2) 1 5 = q11EdgeS001G028082P03LogH1 := by
  have hBridge1 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt2 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge6 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge8 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P03LogH1 = N3.frac (12522605565048732950345068269651796906267139127037954311145706321758306751533675130699774883781870807) (37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P03LogH2 = N3.frac (647096849539713226593842643150972417452900690011615792267976800190064162464) (3203879333680333348869083838969164458679142950933176265134937466576289802695) := rfl
  have hInt19 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3203879333680333348869083838969164458679142950933176265134937466576289802695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12419781963131652555769922639185365619525445943416252174926563671526291550152159832615905234898488055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52966621606549262112081 : Int) * (647096849539713226593842643150972417452900690011615792267976800190064162464 : Int) * (12419781963131652555769922639185365619525445943416252174926563671526291550152159832615905234898488055 : Int) = (34274533972360131525048543488810428913897727873900712073047550077338400460505099361289882961127584 : Int) * 3876482435705499860800849 * 3203879333680333348869083838969164458679142950933176265134937466576289802695 := rfl
  have hBridge23 : ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH2) = N3.frac (34274533972360131525048543488810428913897727873900712073047550077338400460505099361289882961127584) (12419781963131652555769922639185365619525445943416252174926563671526291550152159832615905234898488055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12419781963131652555769922639185365619525445943416252174926563671526291550152159832615905234898488055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12419781963131652555769922639185365619525445943416252174926563671526291550152159832615905234898488055 + (34274533972360131525048543488810428913897727873900712073047550077338400460505099361289882961127584 : Int) * 3) * (37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165 : Int) = (12522605565048732950345068269651796906267139127037954311145706321758306751533675130699774883781870807 : Int) * 3 * 12419781963131652555769922639185365619525445943416252174926563671526291550152159832615905234898488055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH2)) = N3.frac (12522605565048732950345068269651796906267139127037954311145706321758306751533675130699774883781870807) (37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12522605565048732950345068269651796906267139127037954311145706321758306751533675130699774883781870807 : Int) * 37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165 = (12522605565048732950345068269651796906267139127037954311145706321758306751533675130699774883781870807 : Int) * 37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH2)) = q11EdgeS001G028082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 1 4 q11EdgeS001G028082P03LogH2 q11EdgeS001G028082P03LogH1 q11EdgeS001G028082P03LogH2_exact hBridge32
theorem q11EdgeS001G028082P03LogH0_exact : hsum (q11EdgeS001G028082P03LogY ^ 2) 0 6 = q11EdgeS001G028082P03LogH0 := by
  have hBridge1 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt2 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge6 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge8 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P03LogH0 = N3.frac (48366160005535824587768601407054217088537764999520464913522870295866648416230745017226541293213469993167354161048841658998484) (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P03LogH1 = N3.frac (12522605565048732950345068269651796906267139127037954311145706321758306751533675130699774883781870807) (37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165) := rfl
  have hInt19 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52966621606549262112081 : Int) * (12522605565048732950345068269651796906267139127037954311145706321758306751533675130699774883781870807 : Int) * (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 : Int) = (221093370164001416637362389886961123602588030032383213340431118811521262796327584048753746248980413117774707571450098639789 : Int) * 3876482435705499860800849 * 37259345889394957667309767917556096858576337830248756524779691014578874650456479497847715704695464165 := rfl
  have hBridge23 : ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH1) = N3.frac (221093370164001416637362389886961123602588030032383213340431118811521262796327584048753746248980413117774707571450098639789) (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 + (221093370164001416637362389886961123602588030032383213340431118811521262796327584048753746248980413117774707571450098639789 : Int) * 1) * (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 : Int) = (48366160005535824587768601407054217088537764999520464913522870295866648416230745017226541293213469993167354161048841658998484 : Int) * 1 * 48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH1)) = N3.frac (48366160005535824587768601407054217088537764999520464913522870295866648416230745017226541293213469993167354161048841658998484) (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48366160005535824587768601407054217088537764999520464913522870295866648416230745017226541293213469993167354161048841658998484 : Int) * 48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 = (48366160005535824587768601407054217088537764999520464913522870295866648416230745017226541293213469993167354161048841658998484 : Int) * 48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P03LogY ^ 2) * q11EdgeS001G028082P03LogH1)) = q11EdgeS001G028082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 0 5 q11EdgeS001G028082P03LogH1 q11EdgeS001G028082P03LogH0 q11EdgeS001G028082P03LogH1_exact hBridge32
theorem q11EdgeS001G028082P03LogP0_exact : (q11EdgeS001G028082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P03LogP0 := by
  have hBridge1 : q11EdgeS001G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082P03LogP1_exact : (q11EdgeS001G028082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P03LogP1 := by
  have hBridge1 : q11EdgeS001G028082P03LogP1 = N3.frac (52966621606549262112081) (3876482435705499860800849) := rfl
  have hBridge2 : q11EdgeS001G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt4 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge8 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge10 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52966621606549262112081 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1 * 3876482435705499860800849 := rfl
  have hBridge15 : (q11EdgeS001G028082P03LogP0 * (q11EdgeS001G028082P03LogY ^ 2)) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52966621606549262112081 : Int) * 3876482435705499860800849 = (52966621606549262112081 : Int) * 3876482435705499860800849 := rfl
  have hBridge19 : (q11EdgeS001G028082P03LogP0 * (q11EdgeS001G028082P03LogY ^ 2)) = q11EdgeS001G028082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 0 q11EdgeS001G028082P03LogP0 q11EdgeS001G028082P03LogP1 q11EdgeS001G028082P03LogP0_exact hBridge19
theorem q11EdgeS001G028082P03LogP2_exact : (q11EdgeS001G028082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P03LogP2 := by
  have hBridge1 : q11EdgeS001G028082P03LogP2 = N3.frac (2805463004411371136142515065311939681006150561) (15027116074333244862076602416764647315403639120801) := rfl
  have hBridge2 : q11EdgeS001G028082P03LogP1 = N3.frac (52966621606549262112081) (3876482435705499860800849) := rfl
  have hBridge3 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt4 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge8 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge10 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge9.trans hBridge8
  have hInt11 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15027116074333244862076602416764647315403639120801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52966621606549262112081 : Int) * (52966621606549262112081 : Int) * (15027116074333244862076602416764647315403639120801 : Int) = (2805463004411371136142515065311939681006150561 : Int) * 3876482435705499860800849 * 3876482435705499860800849 := rfl
  have hBridge15 : (q11EdgeS001G028082P03LogP1 * (q11EdgeS001G028082P03LogY ^ 2)) = N3.frac (2805463004411371136142515065311939681006150561) (15027116074333244862076602416764647315403639120801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15027116074333244862076602416764647315403639120801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15027116074333244862076602416764647315403639120801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2805463004411371136142515065311939681006150561 : Int) * 15027116074333244862076602416764647315403639120801 = (2805463004411371136142515065311939681006150561 : Int) * 15027116074333244862076602416764647315403639120801 := rfl
  have hBridge19 : (q11EdgeS001G028082P03LogP1 * (q11EdgeS001G028082P03LogY ^ 2)) = q11EdgeS001G028082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 1 q11EdgeS001G028082P03LogP1 q11EdgeS001G028082P03LogP2 q11EdgeS001G028082P03LogP1_exact hBridge19
theorem q11EdgeS001G028082P03LogP3_exact : (q11EdgeS001G028082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P03LogP3 := by
  have hBridge1 : q11EdgeS001G028082P03LogP3 = N3.frac (148595897385829938266859003483942683857541719771447932622286343027441) (58252351521460606343074251617621171975984417289694113911544317574114360049) := rfl
  have hBridge2 : q11EdgeS001G028082P03LogP2 = N3.frac (2805463004411371136142515065311939681006150561) (15027116074333244862076602416764647315403639120801) := rfl
  have hBridge3 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt4 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge8 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge10 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge9.trans hBridge8
  have hInt11 : (15027116074333244862076602416764647315403639120801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58252351521460606343074251617621171975984417289694113911544317574114360049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2805463004411371136142515065311939681006150561 : Int) * (52966621606549262112081 : Int) * (58252351521460606343074251617621171975984417289694113911544317574114360049 : Int) = (148595897385829938266859003483942683857541719771447932622286343027441 : Int) * 15027116074333244862076602416764647315403639120801 * 3876482435705499860800849 := rfl
  have hBridge15 : (q11EdgeS001G028082P03LogP2 * (q11EdgeS001G028082P03LogY ^ 2)) = N3.frac (148595897385829938266859003483942683857541719771447932622286343027441) (58252351521460606343074251617621171975984417289694113911544317574114360049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58252351521460606343074251617621171975984417289694113911544317574114360049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58252351521460606343074251617621171975984417289694113911544317574114360049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148595897385829938266859003483942683857541719771447932622286343027441 : Int) * 58252351521460606343074251617621171975984417289694113911544317574114360049 = (148595897385829938266859003483942683857541719771447932622286343027441 : Int) * 58252351521460606343074251617621171975984417289694113911544317574114360049 := rfl
  have hBridge19 : (q11EdgeS001G028082P03LogP2 * (q11EdgeS001G028082P03LogY ^ 2)) = q11EdgeS001G028082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 2 q11EdgeS001G028082P03LogP2 q11EdgeS001G028082P03LogP3 q11EdgeS001G028082P03LogP2_exact hBridge19
theorem q11EdgeS001G028082P03LogP4_exact : (q11EdgeS001G028082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P03LogP4 := by
  have hBridge1 : q11EdgeS001G028082P03LogP4 = N3.frac (7870622669120877022891772786141764653733917976397512479457862581787621899072659911400614721) (225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601) := rfl
  have hBridge2 : q11EdgeS001G028082P03LogP3 = N3.frac (148595897385829938266859003483942683857541719771447932622286343027441) (58252351521460606343074251617621171975984417289694113911544317574114360049) := rfl
  have hBridge3 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt4 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge8 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge10 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge9.trans hBridge8
  have hInt11 : (58252351521460606343074251617621171975984417289694113911544317574114360049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148595897385829938266859003483942683857541719771447932622286343027441 : Int) * (52966621606549262112081 : Int) * (225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601 : Int) = (7870622669120877022891772786141764653733917976397512479457862581787621899072659911400614721 : Int) * 58252351521460606343074251617621171975984417289694113911544317574114360049 * 3876482435705499860800849 := rfl
  have hBridge15 : (q11EdgeS001G028082P03LogP3 * (q11EdgeS001G028082P03LogY ^ 2)) = N3.frac (7870622669120877022891772786141764653733917976397512479457862581787621899072659911400614721) (225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7870622669120877022891772786141764653733917976397512479457862581787621899072659911400614721 : Int) * 225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601 = (7870622669120877022891772786141764653733917976397512479457862581787621899072659911400614721 : Int) * 225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601 := rfl
  have hBridge19 : (q11EdgeS001G028082P03LogP3 * (q11EdgeS001G028082P03LogY ^ 2)) = q11EdgeS001G028082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 3 q11EdgeS001G028082P03LogP3 q11EdgeS001G028082P03LogP4 q11EdgeS001G028082P03LogP3_exact hBridge19
theorem q11EdgeS001G028082P03LogP5_exact : (q11EdgeS001G028082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P03LogP5 := by
  have hBridge1 : q11EdgeS001G028082P03LogP5 = N3.frac (416880292723254268777002259587183807594224632044482605949810766603192776910295228635948742801218781898578200544401) (875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249) := rfl
  have hBridge2 : q11EdgeS001G028082P03LogP4 = N3.frac (7870622669120877022891772786141764653733917976397512479457862581787621899072659911400614721) (225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601) := rfl
  have hBridge3 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt4 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge8 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge10 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge9.trans hBridge8
  have hInt11 : (225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7870622669120877022891772786141764653733917976397512479457862581787621899072659911400614721 : Int) * (52966621606549262112081 : Int) * (875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249 : Int) = (416880292723254268777002259587183807594224632044482605949810766603192776910295228635948742801218781898578200544401 : Int) * 225814217511484591923089502530643011264099017153022766816846612209568937275493815138471004270881601 * 3876482435705499860800849 := rfl
  have hBridge15 : (q11EdgeS001G028082P03LogP4 * (q11EdgeS001G028082P03LogY ^ 2)) = N3.frac (416880292723254268777002259587183807594224632044482605949810766603192776910295228635948742801218781898578200544401) (875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (416880292723254268777002259587183807594224632044482605949810766603192776910295228635948742801218781898578200544401 : Int) * 875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249 = (416880292723254268777002259587183807594224632044482605949810766603192776910295228635948742801218781898578200544401 : Int) * 875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249 := rfl
  have hBridge19 : (q11EdgeS001G028082P03LogP4 * (q11EdgeS001G028082P03LogY ^ 2)) = q11EdgeS001G028082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 4 q11EdgeS001G028082P03LogP4 q11EdgeS001G028082P03LogP5 q11EdgeS001G028082P03LogP4_exact hBridge19
theorem q11EdgeS001G028082P03LogP6_exact : (q11EdgeS001G028082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P03LogP6 := by
  have hBridge1 : q11EdgeS001G028082P03LogP6 = N3.frac (22080740719900100681301819253453406017914171285782659698206738691262953684826724583591304795517409695556487890122250122489968077279008481) (3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401) := rfl
  have hBridge2 : q11EdgeS001G028082P03LogP5 = N3.frac (416880292723254268777002259587183807594224632044482605949810766603192776910295228635948742801218781898578200544401) (875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249) := rfl
  have hBridge3 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hInt4 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge8 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge10 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge9.trans hBridge8
  have hInt11 : (875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (416880292723254268777002259587183807594224632044482605949810766603192776910295228635948742801218781898578200544401 : Int) * (52966621606549262112081 : Int) * (3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401 : Int) = (22080740719900100681301819253453406017914171285782659698206738691262953684826724583591304795517409695556487890122250122489968077279008481 : Int) * 875364847915851330384204345766677381180639581263419667276044348673729584607898498785050682672081628728174171881407119279249 * 3876482435705499860800849 := rfl
  have hBridge15 : (q11EdgeS001G028082P03LogP5 * (q11EdgeS001G028082P03LogY ^ 2)) = N3.frac (22080740719900100681301819253453406017914171285782659698206738691262953684826724583591304795517409695556487890122250122489968077279008481) (3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22080740719900100681301819253453406017914171285782659698206738691262953684826724583591304795517409695556487890122250122489968077279008481 : Int) * 3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401 = (22080740719900100681301819253453406017914171285782659698206738691262953684826724583591304795517409695556487890122250122489968077279008481 : Int) * 3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401 := rfl
  have hBridge19 : (q11EdgeS001G028082P03LogP5 * (q11EdgeS001G028082P03LogY ^ 2)) = q11EdgeS001G028082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03LogY ^ 2) 5 q11EdgeS001G028082P03LogP5 q11EdgeS001G028082P03LogP6 q11EdgeS001G028082P03LogP5_exact hBridge19
def q11EdgeS001G028082P03LogPositive : QI := ⟨((1266019641825 : Rat) / 1099511627776), ((633009820915 : Rat) / 549755813888)⟩
theorem q11EdgeS001G028082P03LogPositive_exact : logPos q11EdgeS001G028082P03LogArgument q11EdgeS001G028082P03LogK = q11EdgeS001G028082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082P03LogArgument q11EdgeS001G028082P03LogK q11EdgeS001G028082P03LogDown q11EdgeS001G028082P03LogUp q11EdgeS001G028082P03LogY q11EdgeS001G028082P03LogH0 q11EdgeS001G028082P03LogP6 q11EdgeS001G028082P03LogPositive
    q11EdgeS001G028082P03LogDown_exact q11EdgeS001G028082P03LogUp_exact q11EdgeS001G028082P03LogY_exact q11EdgeS001G028082P03LogH0_exact q11EdgeS001G028082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P03LogDown = N3.frac (869366843767) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P03LogUp = N3.frac (108670855471) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G028082P03LogY = N3.frac (-230144784009) (1968878471543) := rfl
  have hBridge7 : q11EdgeS001G028082P03LogH0 = N3.frac (48366160005535824587768601407054217088537764999520464913522870295866648416230745017226541293213469993167354161048841658998484) (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695) := rfl
  have hBridge8 : q11EdgeS001G028082P03LogP6 = N3.frac (22080740719900100681301819253453406017914171285782659698206738691262953684826724583591304795517409695556487890122250122489968077279008481) (3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (869366843767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869366843766 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1968878471543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1968878471542 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-230144784009 : Int) * 1 < (0 : Int) * 1968878471543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230144784008 rfl
  have hBridge16 : q11EdgeS001G028082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082P03LogY) = N3.frac (230144784009) (1968878471543) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-230144784009) (1968878471543))
  have hInt18 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-230144784009 : Int) * (48366160005535824587768601407054217088537764999520464913522870295866648416230745017226541293213469993167354161048841658998484 : Int) * (94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 : Int) = (-11131219447818776594063716234098506280794120755454237386097983847523951725220166741894755330148733589106903429184593064509847331438442356 : Int) * 1968878471543 * 48145066635371823171131239017167255964935176969488081700182439177055127153434417433177787546964489580049579453477391560358695 := rfl
  have hBridge22 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0) = N3.frac (-11131219447818776594063716234098506280794120755454237386097983847523951725220166741894755330148733589106903429184593064509847331438442356) (94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11131219447818776594063716234098506280794120755454237386097983847523951725220166741894755330148733589106903429184593064509847331438442356 : Int) * (94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 : Int) = (-22262438895637553188127432468197012561588241510908474772195967695047903450440333483789510660297467178213806858369186129019694662876884712 : Int) * 1 * 94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) = N3.frac (-22262438895637553188127432468197012561588241510908474772195967695047903450440333483789510660297467178213806858369186129019694662876884712) (94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6681067098424657582523079241780501058549912696432427946345883602736462584916079378252418407220628483602561777299865647080742398931100872429241803148080443214743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230144784009 : Int) * (22080740719900100681301819253453406017914171285782659698206738691262953684826724583591304795517409695556487890122250122489968077279008481 : Int) * (6681067098424657582523079241780501058549912696432427946345883602736462584916079378252418407220628483602561777299865647080742398931100872429241803148080443214743 : Int) = (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329 : Int) * 1968878471543 * 3393336457779813818660339416270623010695191050024407121562065440314452527133825141012856021853797630222525636062498357573236825122881480472807282401 := rfl
  have hBridge32 : ((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) = N3.frac (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329) (6681067098424657582523079241780501058549912696432427946345883602736462584916079378252418407220628483602561777299865647080742398931100872429241803148080443214743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1968878471543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-230144784009 : Int) * (-230144784009 : Int) * (3876482435705499860800849 : Int) = (52966621606549262112081 : Int) * 1968878471543 * 1968878471543 := rfl
  have hBridge37 : (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) = N3.frac (52966621606549262112081) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082P03LogY ^ 2) = (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogY) := pow_two q11EdgeS001G028082P03LogY
  have hBridge39 : (q11EdgeS001G028082P03LogY ^ 2) = N3.frac (52966621606549262112081) (3876482435705499860800849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3876482435705499860800849 - (52966621606549262112081 : Int) * 1) * (3876482435705499860800849 : Int) = (3823515814098950598688768 : Int) * 1 * 3876482435705499860800849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2)) = N3.frac (3823515814098950598688768) (3876482435705499860800849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6681067098424657582523079241780501058549912696432427946345883602736462584916079378252418407220628483602561777299865647080742398931100872429241803148080443214743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3876482435705499860800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6589779814450205190154070474115000196959796378603984593846210179573813906809778227481432733529175638276703924334199905296567301742738325863759042460834884222976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3823515814098950598688768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329 : Int) * 3876482435705499860800849 * (6589779814450205190154070474115000196959796378603984593846210179573813906809778227481432733529175638276703924334199905296567301742738325863759042460834884222976 : Int) = (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329 : Int) * 6681067098424657582523079241780501058549912696432427946345883602736462584916079378252418407220628483602561777299865647080742398931100872429241803148080443214743 * (3823515814098950598688768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))) = N3.frac (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329) (6589779814450205190154070474115000196959796378603984593846210179573813906809778227481432733529175638276703924334199905296567301742738325863759042460834884222976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6589779814450205190154070474115000196959796378603984593846210179573813906809778227481432733529175638276703924334199905296567301742738325863759042460834884222976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3294889907225102595077035237057500098479898189301992296923105089786906953404889113740716366764587819138351962167099952648283650871369162931879521230417442111488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329 : Int) * (3294889907225102595077035237057500098479898189301992296923105089786906953404889113740716366764587819138351962167099952648283650871369162931879521230417442111488 : Int) = (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329 : Int) * 1 * 6589779814450205190154070474115000196959796378603984593846210179573813906809778227481432733529175638276703924334199905296567301742738325863759042460834884222976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2)))) = N3.frac (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329) (3294889907225102595077035237057500098479898189301992296923105089786906953404889113740716366764587819138351962167099952648283650871369162931879521230417442111488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G028082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G028082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G028082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((108670855471 : Int) * 1099511627776 - (869366843767 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G028082P03LogUp - q11EdgeS001G028082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869366843767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (869366843767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (869366843767 : Int) = (1 : Int) * 1099511627776 * (869366843767 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082P03LogUp - q11EdgeS001G028082P03LogDown) / q11EdgeS001G028082P03LogDown) = N3.frac (1) (869366843767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3294889907225102595077035237057500098479898189301992296923105089786906953404889113740716366764587819138351962167099952648283650871369162931879521230417442111488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22262438895637553188127432468197012561588241510908474772195967695047903450440333483789510660297467178213806858369186129019694662876884712 : Int) * 3294889907225102595077035237057500098479898189301992296923105089786906953404889113740716366764587819138351962167099952648283650871369162931879521230417442111488 - (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329 : Int) * 94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385) * (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 : Int) = (-42560393589220378143739110732094971738537441623767400612141745911587324374446758020193477636574600671409711063996883593645367743560603494187081915595840282575503 : Int) * 94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 * 3294889907225102595077035237057500098479898189301992296923105089786906953404889113740716366764587819138351962167099952648283650871369162931879521230417442111488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))))) = N3.frac (-42560393589220378143739110732094971738537441623767400612141745911587324374446758020193477636574600671409711063996883593645367743560603494187081915595840282575503) (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42560393589220378143739110732094971738537441623767400612141745911587324374446758020193477636574600671409711063996883593645367743560603494187081915595840282575503 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840) * (17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 : Int) = (19899597916614015769057199305112551834854954652924579191509734489890925652607656809063034864795476022557906635002760727703888400818611260348392616972664807972720573205317662881 : Int) * 181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))))) + ((q11EdgeS001G028082P03LogK : Rat) * L2.lo)) = N3.frac (19899597916614015769057199305112551834854954652924579191509734489890925652607656809063034864795476022557906635002760727703888400818611260348392616972664807972720573205317662881) (17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3294889907225102595077035237057500098479898189301992296923105089786906953404889113740716366764587819138351962167099952648283650871369162931879521230417442111488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22262438895637553188127432468197012561588241510908474772195967695047903450440333483789510660297467178213806858369186129019694662876884712 : Int) * 3294889907225102595077035237057500098479898189301992296923105089786906953404889113740716366764587819138351962167099952648283650871369162931879521230417442111488 + (5081767303740139839355560937024791755338237735266680028761339000729015811217817189881551307694840165783010352530809379045527496414682427289424180329 : Int) * 94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385) * (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 : Int) = (-42560393588661383740327695349765860035464714530680194461262411108423577084366566280959517745687630027563278645760752454866978711865595469581466848594003622739313 : Int) * 94791785209386760904666145198380072461829020834759909045010309631169861505705472238925715682845823573665165940522503971665555240430116385 * 3294889907225102595077035237057500098479898189301992296923105089786906953404889113740716366764587819138351962167099952648283650871369162931879521230417442111488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))))) = N3.frac (-42560393588661383740327695349765860035464714530680194461262411108423577084366566280959517745687630027563278645760752454866978711865595469581466848594003622739313) (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869366843767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42560393588661383740327695349765860035464714530680194461262411108423577084366566280959517745687630027563278645760752454866978711865595469581466848594003622739313 : Int) * 869366843767 + (1 : Int) * 181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840) * (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 : Int) = (-42560393588452934400216963752811792852142894450858541544613964936591127101980027591736936333502326041883295480085704654767672607181904630332914519968314665319793 : Int) * 181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 * 869366843767 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))))) + ((q11EdgeS001G028082P03LogUp - q11EdgeS001G028082P03LogDown) / q11EdgeS001G028082P03LogDown)) = N3.frac (-42560393588452934400216963752811792852142894450858541544613964936591127101980027591736936333502326041883295480085704654767672607181904630332914519968314665319793) (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42560393588452934400216963752811792852142894450858541544613964936591127101980027591736936333502326041883295480085704654767672607181904630332914519968314665319793 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840) * (17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 : Int) = (19899597916687204907840137773004048509569331202548562963631218271306809329625657601407423928434812840493649431352790062628864163397297007365821835000101658060670015814660802399 : Int) * 181218944897380642729236938038162505416394400411609576330770779938279882437268901255739400172052330052609357919190497395655600797925303961253373667672959316131840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))))) + ((q11EdgeS001G028082P03LogUp - q11EdgeS001G028082P03LogDown) / q11EdgeS001G028082P03LogDown)) + ((q11EdgeS001G028082P03LogK : Rat) * L2.hi)) = N3.frac (19899597916687204907840137773004048509569331202548562963631218271306809329625657601407423928434812840493649431352790062628864163397297007365821835000101658060670015814660802399) (17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266019641825 : Int) * 17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 ≤ (19899597916614015769057199305112551834854954652924579191509734489890925652607656809063034864795476022557906635002760727703888400818611260348392616972664807972720573205317662881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5038450602125776751873580183945876810479764923739912798144161344894192167596076024957220622048240222031867980110814718393776452474181101389646436371999248182593373452323782656 rfl
  have hInt115 : (19899597916614015769057199305112551834854954652924579191509734489890925652607656809063034864795476022557906635002760727703888400818611260348392616972664807972720573205317662881 : Int) * 1099511627776 < ((1266019641825 : Int)+1) * 17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12243934737361360349227049435477274722303209358678297835207239024585929677388827430370709844799401727870605271154758534823501150477374528460109200574961135817406626547676217343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))))) + ((q11EdgeS001G028082P03LogK : Rat) * L2.lo))) = N3.frac (1266019641825) 1099511627776 := root129_rdn_cert (1266019641825 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266019641830 : Int)-1) * 17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 < (19899597916687204907840137773004048509569331202548562963631218271306809329625657601407423928434812840493649431352790062628864163397297007365821835000101658060670015814660802399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16381218362929474715298081070348610625416705809168351589700599606503997631493440745985178028314386608908800483759309255762339026572095138200518757831538117573361571026775834623 rfl
  have hInt119 : (19899597916687204907840137773004048509569331202548562963631218271306809329625657601407423928434812840493649431352790062628864163397297007365821835000101658060670015814660802399 : Int) * 1099511627776 ≤ (1266019641830 : Int) * 17282385339487137101100629619423151532782974282418210633351400369480121844984903455327930466847641949902473251265573253217277602951555629849755636946960384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 901166976557662385802548549074540907366268473249859043650800762976124213491462709342752438533255340993672767506263997454938576379460491649236879115422266426638428973224165376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))))) + ((q11EdgeS001G028082P03LogUp - q11EdgeS001G028082P03LogDown) / q11EdgeS001G028082P03LogDown)) + ((q11EdgeS001G028082P03LogK : Rat) * L2.hi))) = N3.frac (1266019641830) 1099511627776 := root129_rup_cert (1266019641830 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082P03LogPositive.lo = N3.frac (1266019641825) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G028082P03LogPositive.hi = N3.frac (633009820915) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266019641825 : Int) * 1099511627776 = (1266019641825 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))))) + ((q11EdgeS001G028082P03LogK : Rat) * L2.lo))) = q11EdgeS001G028082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266019641830 : Int) * 549755813888 = (633009820915 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082P03LogY * q11EdgeS001G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P03LogY) * q11EdgeS001G028082P03LogP6) / ((1 : Rat) - (q11EdgeS001G028082P03LogY ^ 2))))) + ((q11EdgeS001G028082P03LogUp - q11EdgeS001G028082P03LogDown) / q11EdgeS001G028082P03LogDown)) + ((q11EdgeS001G028082P03LogK : Rat) * L2.hi))) = q11EdgeS001G028082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082P03LogValue : QI := ⟨((1266019641825 : Rat) / 1099511627776), ((633009820915 : Rat) / 549755813888)⟩
theorem q11EdgeS001G028082P03LogValue_exact : logI q11EdgeS001G028082P03LogArgument = q11EdgeS001G028082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082P03LogArgument q11EdgeS001G028082P03LogK q11EdgeS001G028082P03LogPositive q11EdgeS001G028082P03LogValue q11EdgeS001G028082P03LogK_exact q11EdgeS001G028082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P03LogArgument = N3.frac (4969148317510631861390793457287697156157121) (1571153878944549401680036343508438376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1571153878944549401680036343508438376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1571153878944549401680036343508438376562499 rfl
  have hInt7 : (0 : Int) * 1571153878944549401680036343508438376562500 < (4969148317510631861390793457287697156157121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4969148317510631861390793457287697156157120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P03LogPositive.lo = N3.frac (1266019641825) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G028082P03LogPositive.hi = N3.frac (633009820915) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G028082P03LogValue.lo = N3.frac (1266019641825) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G028082P03LogValue.hi = N3.frac (633009820915) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1266019641825 : Int) * 1099511627776 = (1266019641825 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G028082P03LogPositive.lo = q11EdgeS001G028082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633009820915 : Int) * 549755813888 = (633009820915 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G028082P03LogPositive.hi = q11EdgeS001G028082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082P03AtanMagnitude : Rat := ((741356770149019983413 : Rat) / 50176988637500000000)
def q11EdgeS001G028082P03AtanReduced : Rat := ((50176988637500000000 : Rat) / 741356770149019983413)
def q11EdgeS001G028082P03AtanRatio : Rat := ((50176988637500000000 : Rat) / 741356770149019983413)
def q11EdgeS001G028082P03AtanDown : Rat := ((74417857467 : Rat) / 1099511627776)
def q11EdgeS001G028082P03AtanUp : Rat := ((18604464367 : Rat) / 274877906944)
def q11EdgeS001G028082P03AtanIndex : Nat := 0
theorem q11EdgeS001G028082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082P03AtanArgument = q11EdgeS001G028082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082P03AtanArgument = N3.frac (741356770149019983413) (50176988637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (50176988637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50176988637499999999 rfl
  have hInt5 : (0 : Int) * 50176988637500000000 ≤ (741356770149019983413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741356770149019983413 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082P03AtanMagnitude = N3.frac (741356770149019983413) (50176988637500000000) := rfl
  have hInt8 : (50176988637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50176988637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741356770149019983413 : Int) * 50176988637500000000 = (741356770149019983413 : Int) * 50176988637500000000 := rfl
  have hBridge11 : q11EdgeS001G028082P03AtanArgument = q11EdgeS001G028082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082P03AtanMagnitude = q11EdgeS001G028082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G028082P03AtanMagnitude = N3.frac (741356770149019983413) (50176988637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (50176988637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50176988637499999999 rfl
  have hInt5 : (1 : Int) * 50176988637500000000 < (741356770149019983413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 691179781511519983412 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (50176988637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 50176988637500000000 * (741356770149019983413 : Int) = (50176988637500000000 : Int) * 1 * (741356770149019983413 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082P03AtanMagnitude) = N3.frac (50176988637500000000) (741356770149019983413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082P03AtanReduced = N3.frac (50176988637500000000) (741356770149019983413) := rfl
  have hInt14 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (50176988637500000000 : Int) * 741356770149019983413 = (50176988637500000000 : Int) * 741356770149019983413 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082P03AtanMagnitude) = q11EdgeS001G028082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082P03AtanIndex_exact : atIdx q11EdgeS001G028082P03AtanReduced = q11EdgeS001G028082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G028082P03AtanReduced = N3.frac (50176988637500000000) (741356770149019983413) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (741356770149019983413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741356770149019983412 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (50176988637500000000 : Int) * 8 < (1 : Int) * 741356770149019983413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339940861049019983412 rfl
  have hBridge13 : q11EdgeS001G028082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082P03AtanIndex]
theorem q11EdgeS001G028082P03AtanRatio_exact : (q11EdgeS001G028082P03AtanReduced - (q11EdgeS001G028082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082P03AtanReduced * ((q11EdgeS001G028082P03AtanIndex : Rat) / 4)) = q11EdgeS001G028082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G028082P03AtanReduced = N3.frac (50176988637500000000) (741356770149019983413) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((50176988637500000000 : Int) * 1 - (0 : Int) * 741356770149019983413) * (741356770149019983413 : Int) = (50176988637500000000 : Int) * 741356770149019983413 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082P03AtanReduced - ((q11EdgeS001G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (50176988637500000000) (741356770149019983413) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50176988637500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 741356770149019983413 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082P03AtanReduced * ((q11EdgeS001G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082P03AtanReduced * ((q11EdgeS001G028082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (50176988637500000000 : Int) * 1 * (741356770149019983413 : Int) = (50176988637500000000 : Int) * 741356770149019983413 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P03AtanReduced - ((q11EdgeS001G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P03AtanReduced * ((q11EdgeS001G028082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (50176988637500000000) (741356770149019983413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082P03AtanRatio = N3.frac (50176988637500000000) (741356770149019983413) := rfl
  have hInt35 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (741356770149019983413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (50176988637500000000 : Int) * 741356770149019983413 = (50176988637500000000 : Int) * 741356770149019983413 := rfl
  have hBridge38 : ((q11EdgeS001G028082P03AtanReduced - ((q11EdgeS001G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P03AtanReduced * ((q11EdgeS001G028082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082P03AtanDown_exact : rdn q11EdgeS001G028082P03AtanRatio = q11EdgeS001G028082P03AtanDown := by
  have hBridge1 : q11EdgeS001G028082P03AtanRatio = N3.frac (50176988637500000000) (741356770149019983413) := rfl
  have hInt2 : 0 < (741356770149019983413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74417857467 : Int) * 741356770149019983413 ≤ (50176988637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570231919836661805129 rfl
  have hInt4 : (50176988637500000000 : Int) * 1099511627776 < ((74417857467 : Int)+1) * 741356770149019983413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171124850312358178283 rfl
  have hBridge5 : (rdn q11EdgeS001G028082P03AtanRatio) = N3.frac (74417857467) 1099511627776 := root129_rdn_cert (74417857467 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74417857467 : Int) * 1099511627776 = (74417857467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082P03AtanRatio) = q11EdgeS001G028082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082P03AtanUp_exact : rup q11EdgeS001G028082P03AtanRatio = q11EdgeS001G028082P03AtanUp := by
  have hBridge1 : q11EdgeS001G028082P03AtanRatio = N3.frac (50176988637500000000) (741356770149019983413) := rfl
  have hInt2 : 0 < (741356770149019983413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74417857468 : Int)-1) * 741356770149019983413 < (50176988637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570231919836661805128 rfl
  have hInt4 : (50176988637500000000 : Int) * 1099511627776 ≤ (74417857468 : Int) * 741356770149019983413 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171124850312358178284 rfl
  have hBridge5 : (rup q11EdgeS001G028082P03AtanRatio) = N3.frac (74417857468) 1099511627776 := root129_rup_cert (74417857468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P03AtanUp = N3.frac (18604464367) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74417857468 : Int) * 274877906944 = (18604464367 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082P03AtanRatio) = q11EdgeS001G028082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082P03AtanH0 : Rat := ((992652289832017232583329115511225673225199046041491652006989595105008425127680255469040572896404306640766769334070015081077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G028082P03AtanH1 : Rat := ((820102082765926248605526944076869491252806209620741086890796098386073357633038421836826016028877641 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G028082P03AtanH2 : Rat := ((135603643937243945779474812359729775379220290827918202219833920931669778757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G028082P03AtanH3 : Rat := ((16019452805715359862986105021609192088781944122391 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G028082P03AtanH4 : Rat := ((13248341858171112372863135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G028082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P03AtanP1 : Rat := ((5538017509978727656089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082P03AtanP2 : Rat := ((30669637940830986873884732749395467858775921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082P03AtanP3 : Rat := ((169848991941029934172250601065915740096925792694740081829002232969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082P03AtanP4 : Rat := ((940626691421659576710564928619808226942633514310610760131798389549998469796296489398241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082P03AtanP5 : Rat := ((5209207087446508194610509160658244270381662440594607132219859536951711803175672575459957456163308652009539449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082P03AtanP6 : Rat := ((28848680063384051525443706588608925427670482855665265115140227195130557689526398302846729847113545420346391547372563245588150554961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082P03AtanH6_exact : hsum (-q11EdgeS001G028082P03AtanDown ^ 2) 6 0 = q11EdgeS001G028082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge8 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (-5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082P03AtanH5_exact : hsum (-q11EdgeS001G028082P03AtanDown ^ 2) 5 1 = q11EdgeS001G028082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge8 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (-5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5538017509978727656089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH6)) = q11EdgeS001G028082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P03AtanDown ^ 2) 5 0 q11EdgeS001G028082P03AtanH6 q11EdgeS001G028082P03AtanH5 q11EdgeS001G028082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b4ed61da5be8948 : q11EdgeS001G028082P03AtanH4 = N3.frac (13248341858171112372863135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanH4_exact : hsum (-q11EdgeS001G028082P03AtanDown ^ 2) 4 2 = q11EdgeS001G028082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge8 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (-5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P03AtanH4 = N3.frac (13248341858171112372863135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b4ed61da5be8948
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5538017509978727656089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5538017509978727656089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH5) = N3.frac (-5538017509978727656089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5538017509978727656089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248341858171112372863135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH5)) = N3.frac (13248341858171112372863135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248341858171112372863135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248341858171112372863135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH5)) = q11EdgeS001G028082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P03AtanDown ^ 2) 4 1 q11EdgeS001G028082P03AtanH5 q11EdgeS001G028082P03AtanH4 q11EdgeS001G028082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_243367c49670c691 : q11EdgeS001G028082P03AtanH3 = N3.frac (16019452805715359862986105021609192088781944122391) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanH3_exact : hsum (-q11EdgeS001G028082P03AtanDown ^ 2) 3 3 = q11EdgeS001G028082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge8 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (-5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P03AtanH3 = N3.frac (16019452805715359862986105021609192088781944122391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_243367c49670c691
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P03AtanH4 = N3.frac (13248341858171112372863135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b4ed61da5be8948
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5538017509978727656089 : Int) * (13248341858171112372863135 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8152172132081748179204019752845875347616264335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH4) = N3.frac (-8152172132081748179204019752845875347616264335) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8152172132081748179204019752845875347616264335 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16019452805715359862986105021609192088781944122391 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH4)) = N3.frac (16019452805715359862986105021609192088781944122391) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16019452805715359862986105021609192088781944122391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16019452805715359862986105021609192088781944122391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH4)) = q11EdgeS001G028082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P03AtanDown ^ 2) 3 2 q11EdgeS001G028082P03AtanH4 q11EdgeS001G028082P03AtanH3 q11EdgeS001G028082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d9e5e4ef66c4b36 : q11EdgeS001G028082P03AtanH2 = N3.frac (135603643937243945779474812359729775379220290827918202219833920931669778757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanH2_exact : hsum (-q11EdgeS001G028082P03AtanDown ^ 2) 2 4 = q11EdgeS001G028082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge8 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (-5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P03AtanH2 = N3.frac (135603643937243945779474812359729775379220290827918202219833920931669778757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d9e5e4ef66c4b36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P03AtanH3 = N3.frac (16019452805715359862986105021609192088781944122391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_243367c49670c691
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5538017509978727656089 : Int) * (16019452805715359862986105021609192088781944122391 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-88716010138329519687819039494990067899193846300891511105951313572388799 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH3) = N3.frac (-88716010138329519687819039494990067899193846300891511105951313572388799) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-88716010138329519687819039494990067899193846300891511105951313572388799 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135603643937243945779474812359729775379220290827918202219833920931669778757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH3)) = N3.frac (135603643937243945779474812359729775379220290827918202219833920931669778757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135603643937243945779474812359729775379220290827918202219833920931669778757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135603643937243945779474812359729775379220290827918202219833920931669778757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH3)) = q11EdgeS001G028082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P03AtanDown ^ 2) 2 3 q11EdgeS001G028082P03AtanH3 q11EdgeS001G028082P03AtanH2 q11EdgeS001G028082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d43e3957df368ac : q11EdgeS001G028082P03AtanH1 = N3.frac (820102082765926248605526944076869491252806209620741086890796098386073357633038421836826016028877641) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanH1_exact : hsum (-q11EdgeS001G028082P03AtanDown ^ 2) 1 5 = q11EdgeS001G028082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge8 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (-5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P03AtanH1 = N3.frac (820102082765926248605526944076869491252806209620741086890796098386073357633038421836826016028877641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d43e3957df368ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P03AtanH2 = N3.frac (135603643937243945779474812359729775379220290827918202219833920931669778757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d9e5e4ef66c4b36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5538017509978727656089 : Int) * (135603643937243945779474812359729775379220290827918202219833920931669778757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-750975354541377705518804266136024289745010495523409846271640208493745597502729974004795813901373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH2) = N3.frac (-750975354541377705518804266136024289745010495523409846271640208493745597502729974004795813901373) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-750975354541377705518804266136024289745010495523409846271640208493745597502729974004795813901373 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820102082765926248605526944076869491252806209620741086890796098386073357633038421836826016028877641 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH2)) = N3.frac (820102082765926248605526944076869491252806209620741086890796098386073357633038421836826016028877641) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820102082765926248605526944076869491252806209620741086890796098386073357633038421836826016028877641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820102082765926248605526944076869491252806209620741086890796098386073357633038421836826016028877641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH2)) = q11EdgeS001G028082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P03AtanDown ^ 2) 1 4 q11EdgeS001G028082P03AtanH2 q11EdgeS001G028082P03AtanH1 q11EdgeS001G028082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c798adbfed3137f7 : q11EdgeS001G028082P03AtanH0 = N3.frac (992652289832017232583329115511225673225199046041491652006989595105008425127680255469040572896404306640766769334070015081077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanH0_exact : hsum (-q11EdgeS001G028082P03AtanDown ^ 2) 0 6 = q11EdgeS001G028082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge8 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (-5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P03AtanH0 = N3.frac (992652289832017232583329115511225673225199046041491652006989595105008425127680255469040572896404306640766769334070015081077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c798adbfed3137f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P03AtanH1 = N3.frac (820102082765926248605526944076869491252806209620741086890796098386073357633038421836826016028877641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d43e3957df368ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5538017509978727656089 : Int) * (820102082765926248605526944076869491252806209620741086890796098386073357633038421836826016028877641 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1513913231442574434199765709933898391737684197759400432814257163140909348803604463372888116448758462055951875437769868683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH1) = N3.frac (-1513913231442574434199765709933898391737684197759400432814257163140909348803604463372888116448758462055951875437769868683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1513913231442574434199765709933898391737684197759400432814257163140909348803604463372888116448758462055951875437769868683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992652289832017232583329115511225673225199046041491652006989595105008425127680255469040572896404306640766769334070015081077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH1)) = N3.frac (992652289832017232583329115511225673225199046041491652006989595105008425127680255469040572896404306640766769334070015081077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992652289832017232583329115511225673225199046041491652006989595105008425127680255469040572896404306640766769334070015081077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992652289832017232583329115511225673225199046041491652006989595105008425127680255469040572896404306640766769334070015081077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P03AtanDown ^ 2)) * q11EdgeS001G028082P03AtanH1)) = q11EdgeS001G028082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P03AtanDown ^ 2) 0 5 q11EdgeS001G028082P03AtanH1 q11EdgeS001G028082P03AtanH0 q11EdgeS001G028082P03AtanH1_exact hBridge33
theorem q11EdgeS001G028082P03AtanP0_exact : (q11EdgeS001G028082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2fc4d3968f826a6b : q11EdgeS001G028082P03AtanP1 = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanP1_exact : (q11EdgeS001G028082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G028082P03AtanP1 = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2fc4d3968f826a6b
  have hBridge2 : q11EdgeS001G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge10 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5538017509978727656089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P03AtanP0 * (q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5538017509978727656089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5538017509978727656089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P03AtanP0 * (q11EdgeS001G028082P03AtanDown ^ 2)) = q11EdgeS001G028082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03AtanDown ^ 2) 0 q11EdgeS001G028082P03AtanP0 q11EdgeS001G028082P03AtanP1 q11EdgeS001G028082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c24d76ba08153475 : q11EdgeS001G028082P03AtanP2 = N3.frac (30669637940830986873884732749395467858775921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanP2_exact : (q11EdgeS001G028082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G028082P03AtanP2 = N3.frac (30669637940830986873884732749395467858775921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c24d76ba08153475
  have hBridge2 : q11EdgeS001G028082P03AtanP1 = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2fc4d3968f826a6b
  have hBridge3 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge10 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5538017509978727656089 : Int) * (5538017509978727656089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30669637940830986873884732749395467858775921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P03AtanP1 * (q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (30669637940830986873884732749395467858775921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30669637940830986873884732749395467858775921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30669637940830986873884732749395467858775921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P03AtanP1 * (q11EdgeS001G028082P03AtanDown ^ 2)) = q11EdgeS001G028082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03AtanDown ^ 2) 1 q11EdgeS001G028082P03AtanP1 q11EdgeS001G028082P03AtanP2 q11EdgeS001G028082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3433232501e1fee9 : q11EdgeS001G028082P03AtanP3 = N3.frac (169848991941029934172250601065915740096925792694740081829002232969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanP3_exact : (q11EdgeS001G028082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G028082P03AtanP3 = N3.frac (169848991941029934172250601065915740096925792694740081829002232969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3433232501e1fee9
  have hBridge2 : q11EdgeS001G028082P03AtanP2 = N3.frac (30669637940830986873884732749395467858775921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c24d76ba08153475
  have hBridge3 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge10 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30669637940830986873884732749395467858775921 : Int) * (5538017509978727656089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (169848991941029934172250601065915740096925792694740081829002232969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P03AtanP2 * (q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (169848991941029934172250601065915740096925792694740081829002232969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169848991941029934172250601065915740096925792694740081829002232969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (169848991941029934172250601065915740096925792694740081829002232969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P03AtanP2 * (q11EdgeS001G028082P03AtanDown ^ 2)) = q11EdgeS001G028082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03AtanDown ^ 2) 2 q11EdgeS001G028082P03AtanP2 q11EdgeS001G028082P03AtanP3 q11EdgeS001G028082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5adeb80729db22cb : q11EdgeS001G028082P03AtanP4 = N3.frac (940626691421659576710564928619808226942633514310610760131798389549998469796296489398241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanP4_exact : (q11EdgeS001G028082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G028082P03AtanP4 = N3.frac (940626691421659576710564928619808226942633514310610760131798389549998469796296489398241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5adeb80729db22cb
  have hBridge2 : q11EdgeS001G028082P03AtanP3 = N3.frac (169848991941029934172250601065915740096925792694740081829002232969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3433232501e1fee9
  have hBridge3 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge10 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169848991941029934172250601065915740096925792694740081829002232969 : Int) * (5538017509978727656089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (940626691421659576710564928619808226942633514310610760131798389549998469796296489398241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P03AtanP3 * (q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (940626691421659576710564928619808226942633514310610760131798389549998469796296489398241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (940626691421659576710564928619808226942633514310610760131798389549998469796296489398241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (940626691421659576710564928619808226942633514310610760131798389549998469796296489398241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P03AtanP3 * (q11EdgeS001G028082P03AtanDown ^ 2)) = q11EdgeS001G028082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03AtanDown ^ 2) 3 q11EdgeS001G028082P03AtanP3 q11EdgeS001G028082P03AtanP4 q11EdgeS001G028082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1193a4b0f9100742 : q11EdgeS001G028082P03AtanP5 = N3.frac (5209207087446508194610509160658244270381662440594607132219859536951711803175672575459957456163308652009539449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanP5_exact : (q11EdgeS001G028082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G028082P03AtanP5 = N3.frac (5209207087446508194610509160658244270381662440594607132219859536951711803175672575459957456163308652009539449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1193a4b0f9100742
  have hBridge2 : q11EdgeS001G028082P03AtanP4 = N3.frac (940626691421659576710564928619808226942633514310610760131798389549998469796296489398241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5adeb80729db22cb
  have hBridge3 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge10 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (940626691421659576710564928619808226942633514310610760131798389549998469796296489398241 : Int) * (5538017509978727656089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5209207087446508194610509160658244270381662440594607132219859536951711803175672575459957456163308652009539449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P03AtanP4 * (q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (5209207087446508194610509160658244270381662440594607132219859536951711803175672575459957456163308652009539449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5209207087446508194610509160658244270381662440594607132219859536951711803175672575459957456163308652009539449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5209207087446508194610509160658244270381662440594607132219859536951711803175672575459957456163308652009539449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P03AtanP4 * (q11EdgeS001G028082P03AtanDown ^ 2)) = q11EdgeS001G028082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03AtanDown ^ 2) 4 q11EdgeS001G028082P03AtanP4 q11EdgeS001G028082P03AtanP5 q11EdgeS001G028082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_804a032c1de240c9 : q11EdgeS001G028082P03AtanP6 = N3.frac (28848680063384051525443706588608925427670482855665265115140227195130557689526398302846729847113545420346391547372563245588150554961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanP6_exact : (q11EdgeS001G028082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G028082P03AtanP6 = N3.frac (28848680063384051525443706588608925427670482855665265115140227195130557689526398302846729847113545420346391547372563245588150554961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_804a032c1de240c9
  have hBridge2 : q11EdgeS001G028082P03AtanP5 = N3.frac (5209207087446508194610509160658244270381662440594607132219859536951711803175672575459957456163308652009539449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1193a4b0f9100742
  have hBridge3 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74417857467 : Int) * (74417857467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5538017509978727656089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P03AtanDown ^ 2) = (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanDown) := pow_two q11EdgeS001G028082P03AtanDown
  have hBridge10 : (q11EdgeS001G028082P03AtanDown ^ 2) = N3.frac (5538017509978727656089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5209207087446508194610509160658244270381662440594607132219859536951711803175672575459957456163308652009539449 : Int) * (5538017509978727656089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28848680063384051525443706588608925427670482855665265115140227195130557689526398302846729847113545420346391547372563245588150554961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P03AtanP5 * (q11EdgeS001G028082P03AtanDown ^ 2)) = N3.frac (28848680063384051525443706588608925427670482855665265115140227195130557689526398302846729847113545420346391547372563245588150554961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28848680063384051525443706588608925427670482855665265115140227195130557689526398302846729847113545420346391547372563245588150554961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28848680063384051525443706588608925427670482855665265115140227195130557689526398302846729847113545420346391547372563245588150554961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P03AtanP5 * (q11EdgeS001G028082P03AtanDown ^ 2)) = q11EdgeS001G028082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P03AtanDown ^ 2) 5 q11EdgeS001G028082P03AtanP5 q11EdgeS001G028082P03AtanP6 q11EdgeS001G028082P03AtanP5_exact hBridge19
def q11EdgeS001G028082P03AtanSeries : QI := ⟨((1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Rat) / (5005 * 2 ^ 520)), ((1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G028082P03AtanShifted : QI := ⟨((1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Rat) / (5005 * 2 ^ 520)), ((1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G028082P03AtanPositive : QI := ⟨((492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673 : Rat) / (95462799072265625 * 2 ^ 520)), ((492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G028082P03AtanValue : QI := ⟨((826402145997 : Rat) / 549755813888), ((413201072999 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f670617e1636dab9 : q11EdgeS001G028082P03AtanSeries.lo = N3.frac (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_679ce153e4fa0549 : q11EdgeS001G028082P03AtanSeries.hi = N3.frac (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanSeries_exact : atser q11EdgeS001G028082P03AtanRatio = q11EdgeS001G028082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082P03AtanRatio q11EdgeS001G028082P03AtanDown q11EdgeS001G028082P03AtanUp q11EdgeS001G028082P03AtanH0 q11EdgeS001G028082P03AtanP6 q11EdgeS001G028082P03AtanSeries
    q11EdgeS001G028082P03AtanDown_exact q11EdgeS001G028082P03AtanUp_exact q11EdgeS001G028082P03AtanH0_exact q11EdgeS001G028082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P03AtanDown = N3.frac (74417857467) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P03AtanUp = N3.frac (18604464367) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G028082P03AtanH0 = N3.frac (992652289832017232583329115511225673225199046041491652006989595105008425127680255469040572896404306640766769334070015081077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c798adbfed3137f7
  have hBridge7 : q11EdgeS001G028082P03AtanP6 = N3.frac (28848680063384051525443706588608925427670482855665265115140227195130557689526398302846729847113545420346391547372563245588150554961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_804a032c1de240c9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74417857467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74417857467 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (74417857467 : Int) * (992652289832017232583329115511225673225199046041491652006989595105008425127680255469040572896404306640766769334070015081077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (73871056619010231787473974318465570988543980801020096327126516176276557878985850527845208585044639048397543011892888889302128634851959 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanH0) = N3.frac (73871056619010231787473974318465570988543980801020096327126516176276557878985850527845208585044639048397543011892888889302128634851959) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74417857467 : Int) * (28848680063384051525443706588608925427670482855665265115140227195130557689526398302846729847113545420346391547372563245588150554961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2146856961067998872101453680843267818280414010995964832801272771125223038595396347635118642109550524456368367940144989956621904583224647743787 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanP6) = N3.frac (2146856961067998872101453680843267818280414010995964832801272771125223038595396347635118642109550524456368367940144989956621904583224647743787) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2146856961067998872101453680843267818280414010995964832801272771125223038595396347635118642109550524456368367940144989956621904583224647743787 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2146856961067998872101453680843267818280414010995964832801272771125223038595396347635118642109550524456368367940144989956621904583224647743787 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanP6) / (13 : Rat)) = N3.frac (2146856961067998872101453680843267818280414010995964832801272771125223038595396347635118642109550524456368367940144989956621904583224647743787) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((73871056619010231787473974318465570988543980801020096327126516176276557878985850527845208585044639048397543011892888889302128634851959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2146856961067998872101453680843267818280414010995964832801272771125223038595396347635118642109550524456368367940144989956621904583224647743787 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanH0) - ((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanP6) / (13 : Rat))) = N3.frac (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((73871056619010231787473974318465570988543980801020096327126516176276557878985850527845208585044639048397543011892888889302128634851959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2146856961067998872101453680843267818280414010995964832801272771125223038595396347635118642109550524456368367940144989956621904583224647743787 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160960159696163912507004483274241146777723421275996100530403701289828983519373342391391940905085612844400228878640044257619111044270194537659890664351460342187 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanH0) + ((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanP6) / (13 : Rat))) = N3.frac (1160960159696163912507004483274241146777723421275996100530403701289828983519373342391391940905085612844400228878640044257619111044270194537659890664351460342187) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18604464367 : Int) * 1099511627776 - (74417857467 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082P03AtanUp - q11EdgeS001G028082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1160960159696163912507004483274241146777723421275996100530403701289828983519373342391391940905085612844400228878640044257619111044270194537659890664351460342187 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanH0) + ((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P03AtanUp - q11EdgeS001G028082P03AtanDown)) = N3.frac (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082P03AtanSeries.lo = N3.frac (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f670617e1636dab9
  have hBridge52 : q11EdgeS001G028082P03AtanSeries.hi = N3.frac (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_679ce153e4fa0549
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanH0) - ((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanP6) / (13 : Rat))) = q11EdgeS001G028082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanH0) + ((q11EdgeS001G028082P03AtanDown * q11EdgeS001G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P03AtanUp - q11EdgeS001G028082P03AtanDown)) = q11EdgeS001G028082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_77d3ae6d87f0fd67 : q11EdgeS001G028082P03AtanShifted.lo = N3.frac (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a9b187cbdef49ca : q11EdgeS001G028082P03AtanShifted.hi = N3.frac (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanShifted_exact : atanS q11EdgeS001G028082P03AtanReduced = q11EdgeS001G028082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082P03AtanReduced q11EdgeS001G028082P03AtanRatio q11EdgeS001G028082P03AtanIndex q11EdgeS001G028082P03AtanSeries q11EdgeS001G028082P03AtanShifted
    q11EdgeS001G028082P03AtanIndex_exact q11EdgeS001G028082P03AtanRatio_exact q11EdgeS001G028082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P03AtanSeries.lo = N3.frac (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f670617e1636dab9
  have hBridge5 : q11EdgeS001G028082P03AtanSeries.hi = N3.frac (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_679ce153e4fa0549
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082P03AtanSeries.lo) = N3.frac (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082P03AtanSeries.hi) = N3.frac (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082P03AtanShifted.lo = N3.frac (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d3ae6d87f0fd67
  have hBridge17 : q11EdgeS001G028082P03AtanShifted.hi = N3.frac (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a9b187cbdef49ca
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082P03AtanSeries.lo) = q11EdgeS001G028082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082P03AtanSeries.hi) = q11EdgeS001G028082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f2167ca51728f02d : q11EdgeS001G028082P03AtanPositive.lo = N3.frac (492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d3474f00f9f849f : q11EdgeS001G028082P03AtanPositive.hi = N3.frac (492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P03AtanPositive_exact : atanP q11EdgeS001G028082P03AtanMagnitude = q11EdgeS001G028082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082P03AtanMagnitude q11EdgeS001G028082P03AtanReduced q11EdgeS001G028082P03AtanShifted q11EdgeS001G028082P03AtanPositive
    q11EdgeS001G028082P03AtanReduced_exact q11EdgeS001G028082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P03AtanMagnitude = N3.frac (741356770149019983413) (50176988637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (50176988637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50176988637499999999 rfl
  have hInt7 : (1 : Int) * 50176988637500000000 < (741356770149019983413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 691179781511519983412 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082P03AtanShifted.lo = N3.frac (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d3ae6d87f0fd67
  have hBridge24 : q11EdgeS001G028082P03AtanShifted.hi = N3.frac (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a9b187cbdef49ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1160960159711788264001336024392306040912838218636267834234441881899879064102298327944184867833787744890233006194294978047881751191861911655934728532309442673067 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P03AtanShifted.hi) = N3.frac (492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1160960159696162259427144460915109628658389171959776024611615234396907726539339575969652222449897933803045804524736212853975797132627927938793361581372697626197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P03AtanShifted.lo) = N3.frac (492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082P03AtanPositive.lo = N3.frac (492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2167ca51728f02d
  have hBridge46 : q11EdgeS001G028082P03AtanPositive.hi = N3.frac (492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d3474f00f9f849f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P03AtanShifted.hi) = q11EdgeS001G028082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P03AtanShifted.lo) = q11EdgeS001G028082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082P03AtanValue_exact : atanI q11EdgeS001G028082P03AtanArgument = q11EdgeS001G028082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082P03AtanArgument q11EdgeS001G028082P03AtanMagnitude q11EdgeS001G028082P03AtanPositive q11EdgeS001G028082P03AtanValue
    q11EdgeS001G028082P03AtanMagnitude_exact q11EdgeS001G028082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P03AtanArgument = N3.frac (741356770149019983413) (50176988637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (50176988637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50176988637499999999 rfl
  have hInt7 : (0 : Int) * 50176988637500000000 ≤ (741356770149019983413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741356770149019983413 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P03AtanPositive.lo = N3.frac (492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2167ca51728f02d
  have hBridge10 : q11EdgeS001G028082P03AtanPositive.hi = N3.frac (492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d3474f00f9f849f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1652804291994 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 301750847405526982835936878701806277314682058529048913943700739570646609965033150762335989394633196567841290214313394744614715004443716674502765801998022648901416527748661248 rfl
  have hInt13 : (492553619565361544105574992073472608260084418096093978278959942865650919752636151312424452234161124951495783783015342841279918538352718802203241753624166812143083004274468673 : Int) * 1099511627776 < ((1652804291994 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25915552444876818352383409950636397822203810279861871483576726375776383055074772181479346847189809562962466866855368363407932375799411170135419809698514951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G028082P03AtanPositive.lo) = N3.frac (1652804291994) 1099511627776 := root129_rdn_cert (1652804291994 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1652804291996 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 301785516804238122276006525249126492012244841352866349326024158646106874427655858440537247439722224710220467775275557926560508235237698397393465271115636927319828135344603135 rfl
  have hInt17 : (492553619565659586491822385570931651120366554639844698155323896583760326157093376654366128459177775770117814597631264153861159653074396352582629720271948175679437689657170111 : Int) * 1099511627776 ≤ (1652804291996 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25880883046165678912313763403316183124641027456044436101253307300316118592452064503278088802100781420583289305893205181462139145005429447244720340580900672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G028082P03AtanPositive.hi) = N3.frac (1652804291996) 1099511627776 := root129_rup_cert (1652804291996 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082P03AtanValue.lo = N3.frac (826402145997) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G028082P03AtanValue.hi = N3.frac (413201072999) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652804291994 : Int) * 549755813888 = (826402145997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082P03AtanPositive.lo) = q11EdgeS001G028082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652804291996 : Int) * 274877906944 = (413201072999 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082P03AtanPositive.hi) = q11EdgeS001G028082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082P03 : EV := ⟨⟨((-314623770671 : Rat) / 549755813888), ((-629247541337 : Rat) / 1099511627776)⟩, ⟨((1266019641825 : Rat) / 2199023255552), ((633009820915 : Rat) / 1099511627776)⟩, ⟨((826402145997 : Rat) / 549755813888), ((413201072999 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G028082P03AtU_exact : edge q11EdgeS001G028082P03U q11EdgeS001G028082Y = q11EdgeS001G028082P03 := by
  refine q11Edge082_exact q11EdgeS001G028082P03U q11EdgeS001G028082Y q11EdgeS001G028082P03LogArgument q11EdgeS001G028082P03AtanArgument q11EdgeS001G028082P03LogValue q11EdgeS001G028082P03AtanValue q11EdgeS001G028082P03
    q11EdgeS001G028082P03LogArgument_exact q11EdgeS001G028082P03AtanArgument_exact q11EdgeS001G028082P03LogValue_exact q11EdgeS001G028082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P03U = N3.frac (2224070310447059950239) (1253456771869117711250) := rfl
  have hBridge5 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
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
  have hInt17 : 0 < (1253456771869117711250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253456771869117711249 rfl
  have hInt18 : (0 : Int) * 1253456771869117711250 ≤ (2224070310447059950239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224070310447059950239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082P03LogValue.lo = N3.frac (1266019641825) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G028082P03LogValue.hi = N3.frac (633009820915) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1266019641825 : Int) * (2199023255552 : Int) = (1266019641825 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.lo) = N3.frac (1266019641825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (633009820915 : Int) * (1099511627776 : Int) = (633009820915 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.hi) = N3.frac (633009820915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082P03AtanValue.lo = N3.frac (826402145997) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G028082P03AtanValue.hi = N3.frac (413201072999) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1266019641825 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933003613727 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.lo) - (1 : Rat)) = N3.frac (-933003613727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253456771869117711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2224070310447059950239 : Int) * (-933003613727 : Int) * (2756380591169327801442878095360000 : Int) = (-2075065636830037694495599797330753 : Int) * 1253456771869117711250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2075065636830037694495599797330753) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (826402145997 : Int) * (4306844673702074689754497024 : Int) = (777494457931820345795390625 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082P03AtanValue.lo) = N3.frac (777494457931820345795390625) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2075065636830037694495599797330753 : Int) * 4306844673702074689754497024 + (777494457931820345795390625 : Int) * 2756380591169327801442878095360000) * (2756380591169327801442878095360000 : Int) = (-1577469183753672673186549797330753 : Int) * 2756380591169327801442878095360000 * 4306844673702074689754497024 := rfl
  have hBridge57 : ((q11EdgeS001G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P03AtanValue.lo)) = N3.frac (-1577469183753672673186549797330753) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((633009820915 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466501806861 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.hi) - (1 : Rat)) = N3.frac (-466501806861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253456771869117711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2224070310447059950239 : Int) * (-466501806861 : Int) * (1378190295584663900721439047680000 : Int) = (-1037532818409458671471682248789779 : Int) * 1253456771869117711250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1037532818409458671471682248789779) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (413201072999 : Int) * (2153422336851037344877248512 : Int) = (388747228966380582166171875 : Int) * 1002765417495294169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082P03AtanValue.hi) = N3.frac (388747228966380582166171875) (2153422336851037344877248512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1037532818409458671471682248789779 : Int) * 2153422336851037344877248512 + (388747228966380582166171875 : Int) * 1378190295584663900721439047680000) * (1378190295584663900721439047680000 : Int) = (-788734591870975098885332248789779 : Int) * 1378190295584663900721439047680000 * 2153422336851037344877248512 := rfl
  have hBridge77 : ((q11EdgeS001G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P03AtanValue.hi)) = N3.frac (-788734591870975098885332248789779) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2756380591169327801442878095360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-629247541342 : Int) * 2756380591169327801442878095360000 ≤ (-1577469183753672673186549797330753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 629301147144764989088687479324672 rfl
  have hInt80 : (-1577469183753672673186549797330753 : Int) * 1099511627776 < ((-629247541342 : Int)+1) * 2756380591169327801442878095360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2127079444024562812354190616035327 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P03AtanValue.lo))) = N3.frac (-629247541342) 1099511627776 := root129_rdn_cert (-629247541342 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1378190295584663900721439047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-629247541337 : Int)-1) * 1378190295584663900721439047680000 < (-788734591870975098885332248789779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1246388404275821140431638674538495 rfl
  have hInt84 : (-788734591870975098885332248789779 : Int) * 1099511627776 ≤ (-629247541337 : Int) * 1378190295584663900721439047680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131801891308842760289800373141504 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P03AtanValue.hi))) = N3.frac (-629247541337) 1099511627776 := root129_rup_cert (-629247541337 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082P03.g.lo = N3.frac (-314623770671) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-629247541342 : Int) * 549755813888 = (-314623770671 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P03AtanValue.lo))) = q11EdgeS001G028082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082P03.g.hi = N3.frac (-629247541337) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-629247541337 : Int) * 1099511627776 = (-629247541337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P03AtanValue.hi))) = q11EdgeS001G028082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082P03.l.lo = N3.frac (1266019641825) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1266019641825 : Int) * 2199023255552 = (1266019641825 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.lo) = q11EdgeS001G028082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082P03.l.hi = N3.frac (633009820915) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (633009820915 : Int) * 1099511627776 = (633009820915 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P03LogValue.hi) = q11EdgeS001G028082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082P03.a.lo = N3.frac (826402145997) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (826402145997 : Int) * 549755813888 = (826402145997 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G028082P03AtanValue.lo = q11EdgeS001G028082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082P03.a.hi = N3.frac (413201072999) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (413201072999 : Int) * 274877906944 = (413201072999 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G028082P03AtanValue.hi = q11EdgeS001G028082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082P03_exact : edge (q11EdgeS001G028082X - pinnedEdge 3) q11EdgeS001G028082Y = q11EdgeS001G028082P03 := by
  rw [q11EdgeS001G028082P03U_exact]
  exact q11EdgeS001G028082P03AtU_exact

end Li2Lean.P0.Q11Data
end
