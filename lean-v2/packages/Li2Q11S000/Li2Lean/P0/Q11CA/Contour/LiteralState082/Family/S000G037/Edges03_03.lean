/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082P03U : Rat := ((556486985518482863439 : Rat) / 312758661611864211250)
def q11EdgeS000G037082P03LogArgument : Rat := ((310101654851066003110035225009904722906721 : Rat) / 97817980413244584223120085508584626562500)
def q11EdgeS000G037082P03AtanArgument : Rat := ((556486985518482863439 : Rat) / 20588584206250000000)
theorem q11EdgeS000G037082P03U_exact : q11EdgeS000G037082X - pinnedEdge 3 = q11EdgeS000G037082P03U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312758661611864211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 32 - (20 : Int) * 1251034646447456845000) * (312758661611864211250 : Int) = (556486985518482863439 : Int) * 1251034646447456845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G037082X - pinnedEdge 3) = N3.frac (556486985518482863439) (312758661611864211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082P03U = N3.frac (556486985518482863439) (312758661611864211250) := rfl
  have hInt9 : (312758661611864211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312758661611864211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556486985518482863439 : Int) * 312758661611864211250 = (556486985518482863439 : Int) * 312758661611864211250 := rfl
  have hBridge12 : (q11EdgeS000G037082X - pinnedEdge 3) = q11EdgeS000G037082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082P03LogArgument_exact : q11EdgeS000G037082P03U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082P03LogArgument := by
  have hBridge1 : q11EdgeS000G037082P03U = N3.frac (556486985518482863439) (312758661611864211250) := rfl
  have hInt2 : (312758661611864211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312758661611864211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97817980413244584223120085508584626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556486985518482863439 : Int) * (556486985518482863439 : Int) * (97817980413244584223120085508584626562500 : Int) = (309677765051448156167496162509904722906721 : Int) * 312758661611864211250 * 312758661611864211250 := rfl
  have hBridge6 : (q11EdgeS000G037082P03U * q11EdgeS000G037082P03U) = N3.frac (309677765051448156167496162509904722906721) (97817980413244584223120085508584626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03U ^ 2) = (q11EdgeS000G037082P03U * q11EdgeS000G037082P03U) := pow_two q11EdgeS000G037082P03U
  have hBridge8 : (q11EdgeS000G037082P03U ^ 2) = N3.frac (309677765051448156167496162509904722906721) (97817980413244584223120085508584626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (97817980413244584223120085508584626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97817980413244584223120085508584626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309677765051448156167496162509904722906721 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 97817980413244584223120085508584626562500) * (97817980413244584223120085508584626562500 : Int) = (310101654851066003110035225009904722906721 : Int) * 97817980413244584223120085508584626562500 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082P03U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (310101654851066003110035225009904722906721) (97817980413244584223120085508584626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082P03LogArgument = N3.frac (310101654851066003110035225009904722906721) (97817980413244584223120085508584626562500) := rfl
  have hInt23 : (97817980413244584223120085508584626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97817980413244584223120085508584626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310101654851066003110035225009904722906721 : Int) * 97817980413244584223120085508584626562500 = (310101654851066003110035225009904722906721 : Int) * 97817980413244584223120085508584626562500 := rfl
  have hBridge26 : ((q11EdgeS000G037082P03U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082P03AtanArgument_exact : q11EdgeS000G037082P03U / q11EdgeS000G037082Y = q11EdgeS000G037082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G037082P03U = N3.frac (556486985518482863439) (312758661611864211250) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (312758661611864211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20588584206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556486985518482863439 : Int) * 250206929289491369 * (20588584206250000000 : Int) = (556486985518482863439 : Int) * 312758661611864211250 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082P03U / q11EdgeS000G037082Y) = N3.frac (556486985518482863439) (20588584206250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082P03AtanArgument = N3.frac (556486985518482863439) (20588584206250000000) := rfl
  have hInt10 : (20588584206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20588584206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556486985518482863439 : Int) * 20588584206250000000 = (556486985518482863439 : Int) * 20588584206250000000 := rfl
  have hBridge13 : (q11EdgeS000G037082P03U / q11EdgeS000G037082Y) = q11EdgeS000G037082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082P03LogK : Int := 2
def q11EdgeS000G037082P03LogDown : Rat := ((435707696403 : Rat) / 549755813888)
def q11EdgeS000G037082P03LogUp : Rat := ((871415392807 : Rat) / 1099511627776)
def q11EdgeS000G037082P03LogY : Rat := ((-114048117485 : Rat) / 985463510291)
theorem q11EdgeS000G037082P03LogK_exact : logRed q11EdgeS000G037082P03LogArgument = q11EdgeS000G037082P03LogK := by
  have hBridge1 : q11EdgeS000G037082P03LogArgument = N3.frac (310101654851066003110035225009904722906721) (97817980413244584223120085508584626562500) := rfl
  have hInt2 : (97817980413244584223120085508584626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14542275068043357297967141110737104211319 : Int) * 310101654851066003110035225009904722906721 + (46101785631315738936159514540755998172262 : Int) * 97817980413244584223120085508584626562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082P03LogArgument.num = (310101654851066003110035225009904722906721 : Int) ∧ q11EdgeS000G037082P03LogArgument.den = (97817980413244584223120085508584626562500 : Nat) := N3.canonical hInt2 (-14542275068043357297967141110737104211319) (46101785631315738936159514540755998172262) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310101654851066003110035225009904722906721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310101654851066003110035225009904722906721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310101654851066003110035225009904722906721 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97817980413244584223120085508584626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97817980413244584223120085508584626562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97817980413244584223120085508584626562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97817980413244584223120085508584626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195635960826489168446240171017169253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310101654851066003110035225009904722906721 : Int) * 1 * (195635960826489168446240171017169253125000 : Int) = (310101654851066003110035225009904722906721 : Int) * 97817980413244584223120085508584626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082P03LogArgument / pow2z (1 : Int)) = N3.frac (310101654851066003110035225009904722906721) (195635960826489168446240171017169253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195635960826489168446240171017169253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195635960826489168446240171017169253124999 rfl
  have hInt41 : (4 : Int) * 195635960826489168446240171017169253125000 < (310101654851066003110035225009904722906721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147761121247241335545144990961037156220162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G037082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G037082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310101654851066003110035225009904722906721 : Int) - (Nat.log2 97817980413244584223120085508584626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G037082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G037082P03LogDown_exact : rdn (q11EdgeS000G037082P03LogArgument / pow2z q11EdgeS000G037082P03LogK) = q11EdgeS000G037082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P03LogArgument = N3.frac (310101654851066003110035225009904722906721) (97817980413244584223120085508584626562500) := rfl
  have hInt10 : (97817980413244584223120085508584626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310101654851066003110035225009904722906721 : Int) * 1 * (391271921652978336892480342034338506250000 : Int) = (310101654851066003110035225009904722906721 : Int) * 97817980413244584223120085508584626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P03LogArgument / pow2z q11EdgeS000G037082P03LogK) = N3.frac (310101654851066003110035225009904722906721) (391271921652978336892480342034338506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391271921652978336892480342034338506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871415392806 : Int) * 391271921652978336892480342034338506250000 ≤ (310101654851066003110035225009904722906721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138333665359750049852445041624004883182496 rfl
  have hInt18 : (310101654851066003110035225009904722906721 : Int) * 1099511627776 < ((871415392806 : Int)+1) * 391271921652978336892480342034338506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252938256293228287040035300410333623067503 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082P03LogArgument / pow2z q11EdgeS000G037082P03LogK)) = N3.frac (871415392806) 1099511627776 := root129_rdn_cert (871415392806 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P03LogDown = N3.frac (435707696403) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871415392806 : Int) * 549755813888 = (435707696403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082P03LogArgument / pow2z q11EdgeS000G037082P03LogK)) = q11EdgeS000G037082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P03LogUp_exact : rup (q11EdgeS000G037082P03LogArgument / pow2z q11EdgeS000G037082P03LogK) = q11EdgeS000G037082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P03LogArgument = N3.frac (310101654851066003110035225009904722906721) (97817980413244584223120085508584626562500) := rfl
  have hInt10 : (97817980413244584223120085508584626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310101654851066003110035225009904722906721 : Int) * 1 * (391271921652978336892480342034338506250000 : Int) = (310101654851066003110035225009904722906721 : Int) * 97817980413244584223120085508584626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P03LogArgument / pow2z q11EdgeS000G037082P03LogK) = N3.frac (310101654851066003110035225009904722906721) (391271921652978336892480342034338506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391271921652978336892480342034338506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871415392807 : Int)-1) * 391271921652978336892480342034338506250000 < (310101654851066003110035225009904722906721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138333665359750049852445041624004883182495 rfl
  have hInt18 : (310101654851066003110035225009904722906721 : Int) * 1099511627776 ≤ (871415392807 : Int) * 391271921652978336892480342034338506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252938256293228287040035300410333623067504 rfl
  have hBridge19 : (rup (q11EdgeS000G037082P03LogArgument / pow2z q11EdgeS000G037082P03LogK)) = N3.frac (871415392807) 1099511627776 := root129_rup_cert (871415392807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P03LogUp = N3.frac (871415392807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871415392807 : Int) * 1099511627776 = (871415392807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082P03LogArgument / pow2z q11EdgeS000G037082P03LogK)) = q11EdgeS000G037082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P03LogY_exact : logCoordinate q11EdgeS000G037082P03LogDown = q11EdgeS000G037082P03LogY := by
  have hBridge1 : q11EdgeS000G037082P03LogDown = N3.frac (435707696403) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435707696403 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114048117485 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082P03LogDown - (1 : Rat)) = N3.frac (-114048117485) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435707696403 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985463510291 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082P03LogDown + (1 : Rat)) = N3.frac (985463510291) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114048117485 : Int) * 549755813888 * (985463510291 : Int) = (-114048117485 : Int) * 549755813888 * (985463510291 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082P03LogDown - (1 : Rat)) / (q11EdgeS000G037082P03LogDown + (1 : Rat))) = N3.frac (-114048117485) (985463510291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082P03LogDown = ((q11EdgeS000G037082P03LogDown - (1 : Rat)) / (q11EdgeS000G037082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082P03LogDown = N3.frac (-114048117485) (985463510291) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt23 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114048117485 : Int) * 985463510291 = (-114048117485 : Int) * 985463510291 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082P03LogDown = q11EdgeS000G037082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082P03LogH0 : Rat := ((601296910264662324708246496654973679706004075983906385810700988488657877681462924540198201331125531287527301373767510763868 : Rat) / 598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893)
def q11EdgeS000G037082P03LogH1 : Rat := ((207131393387655091161440425966244632039031283552814516637083355289172867535461454762669691263583911 : Rat) / 616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853)
def q11EdgeS000G037082P03LogH2 : Rat := ((640847840146992570995898813000518613117671717044662788908159920244531489888 : Rat) / 3173558630511600083171619306157318913791253706074621237686946679259348480065)
def q11EdgeS000G037082P03LogH3 : Rat := ((94351145291278514659902863001835548755021145827039 : Rat) / 653574991759536221461409734786293062884618756250373)
def q11EdgeS000G037082P03LogH4 : Rat := ((10799584389182509756478516 : Rat) / 96142694681390926427563419)
def q11EdgeS000G037082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P03LogP1 : Rat := ((13006973101872362725225 : Rat) / 971138330115059862904681)
def q11EdgeS000G037082P03LogP2 : Rat := ((169181349272831153204394275069811988851300625 : Rat) / 943109656218666986235800483097103986846491711761)
def q11EdgeS000G037082P03LogP3 : Rat := ((2200537259330188222753255847692104317361468581962186055510745765625 : Rat) / 915889936655584439587768919525921764441920261493397182593635405269653241)
def q11EdgeS000G037082P03LogP4 : Rat := ((28622328941775686171127030527215383410040940788447206836754311895217872758497754125390625 : Rat) / 889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121)
def q11EdgeS000G037082P03LogP5 : Rat := ((372289862658619198081600796860385062508187550546193119619279298519013444722902855202598029558445876992666015625 : Rat) / 863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401)
def q11EdgeS000G037082P03LogP6 : Rat := ((4842364229700416054412086375257163123625856199189936230309135663923175915874620711373176905519780415973782588180207955853867431640625 : Rat) / 838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081)
theorem q11EdgeS000G037082P03LogH6_exact : hsum (q11EdgeS000G037082P03LogY ^ 2) 6 0 = q11EdgeS000G037082P03LogH6 := by
  have hBridge1 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt2 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge6 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge8 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082P03LogH5_exact : hsum (q11EdgeS000G037082P03LogY ^ 2) 5 1 = q11EdgeS000G037082P03LogH5 := by
  have hBridge1 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt2 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge6 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge8 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13006973101872362725225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971138330115059862904681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH6)) = q11EdgeS000G037082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 5 0 q11EdgeS000G037082P03LogH6 q11EdgeS000G037082P03LogH5 q11EdgeS000G037082P03LogH6_exact hBridge32
theorem q11EdgeS000G037082P03LogH4_exact : hsum (q11EdgeS000G037082P03LogY ^ 2) 4 2 = q11EdgeS000G037082P03LogH4 := by
  have hBridge1 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt2 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge6 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge8 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P03LogH4 = N3.frac (10799584389182509756478516) (96142694681390926427563419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10682521631265658491951491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13006973101872362725225 : Int) * (1 : Int) * (10682521631265658491951491 : Int) = (13006973101872362725225 : Int) * 971138330115059862904681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH5) = N3.frac (13006973101872362725225) (10682521631265658491951491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10682521631265658491951491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96142694681390926427563419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10682521631265658491951491 + (13006973101872362725225 : Int) * 9) * (96142694681390926427563419 : Int) = (10799584389182509756478516 : Int) * 9 * 10682521631265658491951491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH5)) = N3.frac (10799584389182509756478516) (96142694681390926427563419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96142694681390926427563419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96142694681390926427563419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10799584389182509756478516 : Int) * 96142694681390926427563419 = (10799584389182509756478516 : Int) * 96142694681390926427563419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH5)) = q11EdgeS000G037082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 4 1 q11EdgeS000G037082P03LogH5 q11EdgeS000G037082P03LogH4 q11EdgeS000G037082P03LogH5_exact hBridge32
theorem q11EdgeS000G037082P03LogH3_exact : hsum (q11EdgeS000G037082P03LogY ^ 2) 3 3 = q11EdgeS000G037082P03LogH3 := by
  have hBridge1 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt2 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge6 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge8 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P03LogH3 = N3.frac (94351145291278514659902863001835548755021145827039) (653574991759536221461409734786293062884618756250373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P03LogH4 = N3.frac (10799584389182509756478516) (96142694681390926427563419) := rfl
  have hInt19 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96142694681390926427563419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93367855965648031637344247826613294697802679464339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13006973101872362725225 : Int) * (10799584389182509756478516 : Int) * (93367855965648031637344247826613294697802679464339 : Int) = (140469903661497574651230739317464865316923766100 : Int) * 971138330115059862904681 * 96142694681390926427563419 := rfl
  have hBridge23 : ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH4) = N3.frac (140469903661497574651230739317464865316923766100) (93367855965648031637344247826613294697802679464339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93367855965648031637344247826613294697802679464339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (653574991759536221461409734786293062884618756250373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93367855965648031637344247826613294697802679464339 + (140469903661497574651230739317464865316923766100 : Int) * 7) * (653574991759536221461409734786293062884618756250373 : Int) = (94351145291278514659902863001835548755021145827039 : Int) * 7 * 93367855965648031637344247826613294697802679464339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH4)) = N3.frac (94351145291278514659902863001835548755021145827039) (653574991759536221461409734786293062884618756250373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (653574991759536221461409734786293062884618756250373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (653574991759536221461409734786293062884618756250373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94351145291278514659902863001835548755021145827039 : Int) * 653574991759536221461409734786293062884618756250373 = (94351145291278514659902863001835548755021145827039 : Int) * 653574991759536221461409734786293062884618756250373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH4)) = q11EdgeS000G037082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 3 2 q11EdgeS000G037082P03LogH4 q11EdgeS000G037082P03LogH3 q11EdgeS000G037082P03LogH4_exact hBridge32
theorem q11EdgeS000G037082P03LogH2_exact : hsum (q11EdgeS000G037082P03LogY ^ 2) 2 4 = q11EdgeS000G037082P03LogH2 := by
  have hBridge1 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt2 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge6 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge8 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P03LogH2 = N3.frac (640847840146992570995898813000518613117671717044662788908159920244531489888) (3173558630511600083171619306157318913791253706074621237686946679259348480065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P03LogH3 = N3.frac (94351145291278514659902863001835548755021145827039) (653574991759536221461409734786293062884618756250373) := rfl
  have hInt19 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (653574991759536221461409734786293062884618756250373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (634711726102320016634323861231463782758250741214924247537389335851869696013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13006973101872362725225 : Int) * (94351145291278514659902863001835548755021145827039 : Int) * (634711726102320016634323861231463782758250741214924247537389335851869696013 : Int) = (1227222808934510872314990353810966071884195165947708274154116878532358775 : Int) * 971138330115059862904681 * 653574991759536221461409734786293062884618756250373 := rfl
  have hBridge23 : ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH3) = N3.frac (1227222808934510872314990353810966071884195165947708274154116878532358775) (634711726102320016634323861231463782758250741214924247537389335851869696013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (634711726102320016634323861231463782758250741214924247537389335851869696013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3173558630511600083171619306157318913791253706074621237686946679259348480065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 634711726102320016634323861231463782758250741214924247537389335851869696013 + (1227222808934510872314990353810966071884195165947708274154116878532358775 : Int) * 5) * (3173558630511600083171619306157318913791253706074621237686946679259348480065 : Int) = (640847840146992570995898813000518613117671717044662788908159920244531489888 : Int) * 5 * 634711726102320016634323861231463782758250741214924247537389335851869696013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH3)) = N3.frac (640847840146992570995898813000518613117671717044662788908159920244531489888) (3173558630511600083171619306157318913791253706074621237686946679259348480065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3173558630511600083171619306157318913791253706074621237686946679259348480065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3173558630511600083171619306157318913791253706074621237686946679259348480065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (640847840146992570995898813000518613117671717044662788908159920244531489888 : Int) * 3173558630511600083171619306157318913791253706074621237686946679259348480065 = (640847840146992570995898813000518613117671717044662788908159920244531489888 : Int) * 3173558630511600083171619306157318913791253706074621237686946679259348480065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH3)) = q11EdgeS000G037082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 2 3 q11EdgeS000G037082P03LogH3 q11EdgeS000G037082P03LogH2 q11EdgeS000G037082P03LogH3_exact hBridge32
theorem q11EdgeS000G037082P03LogH1_exact : hsum (q11EdgeS000G037082P03LogY ^ 2) 1 5 = q11EdgeS000G037082P03LogH1 := by
  have hBridge1 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt2 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge6 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge8 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P03LogH1 = N3.frac (207131393387655091161440425966244632039031283552814516637083355289172867535461454762669691263583911) (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P03LogH2 = N3.frac (640847840146992570995898813000518613117671717044662788908159920244531489888) (3173558630511600083171619306157318913791253706074621237686946679259348480065) := rfl
  have hInt19 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3173558630511600083171619306157318913791253706074621237686946679259348480065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13006973101872362725225 : Int) * (640847840146992570995898813000518613117671717044662788908159920244531489888 : Int) * (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 : Int) = (1667098123836986405055134849167477256135771369605216328726412871119999544317061528322005042004960 : Int) * 971138330115059862904681 * 3173558630511600083171619306157318913791253706074621237686946679259348480065 := rfl
  have hBridge23 : ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH2) = N3.frac (1667098123836986405055134849167477256135771369605216328726412871119999544317061528322005042004960) (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 + (1667098123836986405055134849167477256135771369605216328726412871119999544317061528322005042004960 : Int) * 3) * (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 : Int) = (207131393387655091161440425966244632039031283552814516637083355289172867535461454762669691263583911 : Int) * 3 * 616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH2)) = N3.frac (207131393387655091161440425966244632039031283552814516637083355289172867535461454762669691263583911) (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207131393387655091161440425966244632039031283552814516637083355289172867535461454762669691263583911 : Int) * 616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 = (207131393387655091161440425966244632039031283552814516637083355289172867535461454762669691263583911 : Int) * 616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH2)) = q11EdgeS000G037082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 1 4 q11EdgeS000G037082P03LogH2 q11EdgeS000G037082P03LogH1 q11EdgeS000G037082P03LogH2_exact hBridge32
theorem q11EdgeS000G037082P03LogH0_exact : hsum (q11EdgeS000G037082P03LogY ^ 2) 0 6 = q11EdgeS000G037082P03LogH0 := by
  have hBridge1 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt2 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge6 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge8 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P03LogH0 = N3.frac (601296910264662324708246496654973679706004075983906385810700988488657877681462924540198201331125531287527301373767510763868) (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P03LogH1 = N3.frac (207131393387655091161440425966244632039031283552814516637083355289172867535461454762669691263583911) (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853) := rfl
  have hInt19 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13006973101872362725225 : Int) * (207131393387655091161440425966244632039031283552814516637083355289172867535461454762669691263583911 : Int) * (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 : Int) = (2694152462346572743017864809154865843349720708333558809830023173293564702688333066379736097218116218700587445400423854975 : Int) * 971138330115059862904681 * 616392885791454314269155873351231464348686536549627900925070827254158603973433179703043058664736853 := rfl
  have hBridge23 : ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH1) = N3.frac (2694152462346572743017864809154865843349720708333558809830023173293564702688333066379736097218116218700587445400423854975) (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 + (2694152462346572743017864809154865843349720708333558809830023173293564702688333066379736097218116218700587445400423854975 : Int) * 1) * (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 : Int) = (601296910264662324708246496654973679706004075983906385810700988488657877681462924540198201331125531287527301373767510763868 : Int) * 1 * 598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH1)) = N3.frac (601296910264662324708246496654973679706004075983906385810700988488657877681462924540198201331125531287527301373767510763868) (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601296910264662324708246496654973679706004075983906385810700988488657877681462924540198201331125531287527301373767510763868 : Int) * 598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 = (601296910264662324708246496654973679706004075983906385810700988488657877681462924540198201331125531287527301373767510763868 : Int) * 598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P03LogY ^ 2) * q11EdgeS000G037082P03LogH1)) = q11EdgeS000G037082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 0 5 q11EdgeS000G037082P03LogH1 q11EdgeS000G037082P03LogH0 q11EdgeS000G037082P03LogH1_exact hBridge32
theorem q11EdgeS000G037082P03LogP0_exact : (q11EdgeS000G037082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P03LogP0 := by
  have hBridge1 : q11EdgeS000G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082P03LogP1_exact : (q11EdgeS000G037082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P03LogP1 := by
  have hBridge1 : q11EdgeS000G037082P03LogP1 = N3.frac (13006973101872362725225) (971138330115059862904681) := rfl
  have hBridge2 : q11EdgeS000G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt4 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge8 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge10 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13006973101872362725225 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 1 * 971138330115059862904681 := rfl
  have hBridge15 : (q11EdgeS000G037082P03LogP0 * (q11EdgeS000G037082P03LogY ^ 2)) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13006973101872362725225 : Int) * 971138330115059862904681 = (13006973101872362725225 : Int) * 971138330115059862904681 := rfl
  have hBridge19 : (q11EdgeS000G037082P03LogP0 * (q11EdgeS000G037082P03LogY ^ 2)) = q11EdgeS000G037082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 0 q11EdgeS000G037082P03LogP0 q11EdgeS000G037082P03LogP1 q11EdgeS000G037082P03LogP0_exact hBridge19
theorem q11EdgeS000G037082P03LogP2_exact : (q11EdgeS000G037082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P03LogP2 := by
  have hBridge1 : q11EdgeS000G037082P03LogP2 = N3.frac (169181349272831153204394275069811988851300625) (943109656218666986235800483097103986846491711761) := rfl
  have hBridge2 : q11EdgeS000G037082P03LogP1 = N3.frac (13006973101872362725225) (971138330115059862904681) := rfl
  have hBridge3 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt4 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge8 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge10 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge9.trans hBridge8
  have hInt11 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (943109656218666986235800483097103986846491711761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13006973101872362725225 : Int) * (13006973101872362725225 : Int) * (943109656218666986235800483097103986846491711761 : Int) = (169181349272831153204394275069811988851300625 : Int) * 971138330115059862904681 * 971138330115059862904681 := rfl
  have hBridge15 : (q11EdgeS000G037082P03LogP1 * (q11EdgeS000G037082P03LogY ^ 2)) = N3.frac (169181349272831153204394275069811988851300625) (943109656218666986235800483097103986846491711761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943109656218666986235800483097103986846491711761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943109656218666986235800483097103986846491711761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169181349272831153204394275069811988851300625 : Int) * 943109656218666986235800483097103986846491711761 = (169181349272831153204394275069811988851300625 : Int) * 943109656218666986235800483097103986846491711761 := rfl
  have hBridge19 : (q11EdgeS000G037082P03LogP1 * (q11EdgeS000G037082P03LogY ^ 2)) = q11EdgeS000G037082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 1 q11EdgeS000G037082P03LogP1 q11EdgeS000G037082P03LogP2 q11EdgeS000G037082P03LogP1_exact hBridge19
theorem q11EdgeS000G037082P03LogP3_exact : (q11EdgeS000G037082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P03LogP3 := by
  have hBridge1 : q11EdgeS000G037082P03LogP3 = N3.frac (2200537259330188222753255847692104317361468581962186055510745765625) (915889936655584439587768919525921764441920261493397182593635405269653241) := rfl
  have hBridge2 : q11EdgeS000G037082P03LogP2 = N3.frac (169181349272831153204394275069811988851300625) (943109656218666986235800483097103986846491711761) := rfl
  have hBridge3 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt4 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge8 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge10 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge9.trans hBridge8
  have hInt11 : (943109656218666986235800483097103986846491711761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915889936655584439587768919525921764441920261493397182593635405269653241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169181349272831153204394275069811988851300625 : Int) * (13006973101872362725225 : Int) * (915889936655584439587768919525921764441920261493397182593635405269653241 : Int) = (2200537259330188222753255847692104317361468581962186055510745765625 : Int) * 943109656218666986235800483097103986846491711761 * 971138330115059862904681 := rfl
  have hBridge15 : (q11EdgeS000G037082P03LogP2 * (q11EdgeS000G037082P03LogY ^ 2)) = N3.frac (2200537259330188222753255847692104317361468581962186055510745765625) (915889936655584439587768919525921764441920261493397182593635405269653241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915889936655584439587768919525921764441920261493397182593635405269653241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915889936655584439587768919525921764441920261493397182593635405269653241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2200537259330188222753255847692104317361468581962186055510745765625 : Int) * 915889936655584439587768919525921764441920261493397182593635405269653241 = (2200537259330188222753255847692104317361468581962186055510745765625 : Int) * 915889936655584439587768919525921764441920261493397182593635405269653241 := rfl
  have hBridge19 : (q11EdgeS000G037082P03LogP2 * (q11EdgeS000G037082P03LogY ^ 2)) = q11EdgeS000G037082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 2 q11EdgeS000G037082P03LogP2 q11EdgeS000G037082P03LogP3 q11EdgeS000G037082P03LogP2_exact hBridge19
theorem q11EdgeS000G037082P03LogP4_exact : (q11EdgeS000G037082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P03LogP4 := by
  have hBridge1 : q11EdgeS000G037082P03LogP4 = N3.frac (28622328941775686171127030527215383410040940788447206836754311895217872758497754125390625) (889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121) := rfl
  have hBridge2 : q11EdgeS000G037082P03LogP3 = N3.frac (2200537259330188222753255847692104317361468581962186055510745765625) (915889936655584439587768919525921764441920261493397182593635405269653241) := rfl
  have hBridge3 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt4 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge8 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge10 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge9.trans hBridge8
  have hInt11 : (915889936655584439587768919525921764441920261493397182593635405269653241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2200537259330188222753255847692104317361468581962186055510745765625 : Int) * (13006973101872362725225 : Int) * (889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121 : Int) = (28622328941775686171127030527215383410040940788447206836754311895217872758497754125390625 : Int) * 915889936655584439587768919525921764441920261493397182593635405269653241 * 971138330115059862904681 := rfl
  have hBridge15 : (q11EdgeS000G037082P03LogP3 * (q11EdgeS000G037082P03LogY ^ 2)) = N3.frac (28622328941775686171127030527215383410040940788447206836754311895217872758497754125390625) (889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28622328941775686171127030527215383410040940788447206836754311895217872758497754125390625 : Int) * 889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121 = (28622328941775686171127030527215383410040940788447206836754311895217872758497754125390625 : Int) * 889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121 := rfl
  have hBridge19 : (q11EdgeS000G037082P03LogP3 * (q11EdgeS000G037082P03LogY ^ 2)) = q11EdgeS000G037082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 3 q11EdgeS000G037082P03LogP3 q11EdgeS000G037082P03LogP4 q11EdgeS000G037082P03LogP3_exact hBridge19
theorem q11EdgeS000G037082P03LogP5_exact : (q11EdgeS000G037082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P03LogP5 := by
  have hBridge1 : q11EdgeS000G037082P03LogP5 = N3.frac (372289862658619198081600796860385062508187550546193119619279298519013444722902855202598029558445876992666015625) (863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401) := rfl
  have hBridge2 : q11EdgeS000G037082P03LogP4 = N3.frac (28622328941775686171127030527215383410040940788447206836754311895217872758497754125390625) (889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121) := rfl
  have hBridge3 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt4 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge8 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge10 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge9.trans hBridge8
  have hInt11 : (889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28622328941775686171127030527215383410040940788447206836754311895217872758497754125390625 : Int) * (13006973101872362725225 : Int) * (863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401 : Int) = (372289862658619198081600796860385062508187550546193119619279298519013444722902855202598029558445876992666015625 : Int) * 889455823652892228382620307866134869190023862264975326010203213930964796498460576772067905721121 * 971138330115059862904681 := rfl
  have hBridge15 : (q11EdgeS000G037082P03LogP4 * (q11EdgeS000G037082P03LogY ^ 2)) = N3.frac (372289862658619198081600796860385062508187550546193119619279298519013444722902855202598029558445876992666015625) (863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372289862658619198081600796860385062508187550546193119619279298519013444722902855202598029558445876992666015625 : Int) * 863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401 = (372289862658619198081600796860385062508187550546193119619279298519013444722902855202598029558445876992666015625 : Int) * 863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401 := rfl
  have hBridge19 : (q11EdgeS000G037082P03LogP4 * (q11EdgeS000G037082P03LogY ^ 2)) = q11EdgeS000G037082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 4 q11EdgeS000G037082P03LogP4 q11EdgeS000G037082P03LogP5 q11EdgeS000G037082P03LogP4_exact hBridge19
theorem q11EdgeS000G037082P03LogP6_exact : (q11EdgeS000G037082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P03LogP6 := by
  have hBridge1 : q11EdgeS000G037082P03LogP6 = N3.frac (4842364229700416054412086375257163123625856199189936230309135663923175915874620711373176905519780415973782588180207955853867431640625) (838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081) := rfl
  have hBridge2 : q11EdgeS000G037082P03LogP5 = N3.frac (372289862658619198081600796860385062508187550546193119619279298519013444722902855202598029558445876992666015625) (863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401) := rfl
  have hBridge3 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hInt4 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge8 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge10 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge9.trans hBridge8
  have hInt11 : (863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372289862658619198081600796860385062508187550546193119619279298519013444722902855202598029558445876992666015625 : Int) * (13006973101872362725225 : Int) * (838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081 : Int) = (4842364229700416054412086375257163123625856199189936230309135663923175915874620711373176905519780415973782588180207955853867431640625 : Int) * 863784643293384923470748386501903050306860541523193112555369358319429023057394792891512936845465245409562357760991467401 * 971138330115059862904681 := rfl
  have hBridge15 : (q11EdgeS000G037082P03LogP5 * (q11EdgeS000G037082P03LogY ^ 2)) = N3.frac (4842364229700416054412086375257163123625856199189936230309135663923175915874620711373176905519780415973782588180207955853867431640625) (838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4842364229700416054412086375257163123625856199189936230309135663923175915874620711373176905519780415973782588180207955853867431640625 : Int) * 838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081 = (4842364229700416054412086375257163123625856199189936230309135663923175915874620711373176905519780415973782588180207955853867431640625 : Int) * 838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081 := rfl
  have hBridge19 : (q11EdgeS000G037082P03LogP5 * (q11EdgeS000G037082P03LogY ^ 2)) = q11EdgeS000G037082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03LogY ^ 2) 5 q11EdgeS000G037082P03LogP5 q11EdgeS000G037082P03LogP6 q11EdgeS000G037082P03LogP5_exact hBridge19
def q11EdgeS000G037082P03LogPositive : QI := ⟨((1268607449169 : Rat) / 1099511627776), ((634303724587 : Rat) / 549755813888)⟩
theorem q11EdgeS000G037082P03LogPositive_exact : logPos q11EdgeS000G037082P03LogArgument q11EdgeS000G037082P03LogK = q11EdgeS000G037082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082P03LogArgument q11EdgeS000G037082P03LogK q11EdgeS000G037082P03LogDown q11EdgeS000G037082P03LogUp q11EdgeS000G037082P03LogY q11EdgeS000G037082P03LogH0 q11EdgeS000G037082P03LogP6 q11EdgeS000G037082P03LogPositive
    q11EdgeS000G037082P03LogDown_exact q11EdgeS000G037082P03LogUp_exact q11EdgeS000G037082P03LogY_exact q11EdgeS000G037082P03LogH0_exact q11EdgeS000G037082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P03LogDown = N3.frac (435707696403) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G037082P03LogUp = N3.frac (871415392807) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082P03LogY = N3.frac (-114048117485) (985463510291) := rfl
  have hBridge7 : q11EdgeS000G037082P03LogH0 = N3.frac (601296910264662324708246496654973679706004075983906385810700988488657877681462924540198201331125531287527301373767510763868) (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893) := rfl
  have hBridge8 : q11EdgeS000G037082P03LogP6 = N3.frac (4842364229700416054412086375257163123625856199189936230309135663923175915874620711373176905519780415973782588180207955853867431640625) (838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435707696403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435707696402 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985463510291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985463510290 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114048117485 : Int) * 1 < (0 : Int) * 985463510291 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114048117484 rfl
  have hBridge16 : q11EdgeS000G037082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082P03LogY) = N3.frac (114048117485) (985463510291) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114048117485) (985463510291))
  have hInt18 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114048117485 : Int) * (601296910264662324708246496654973679706004075983906385810700988488657877681462924540198201331125531287527301373767510763868 : Int) * (589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 : Int) = (-68576780665231711252179314798846097732693113117701422458180563305360086223786243024632214070597887979562956982220438964673619757031980 : Int) * 985463510291 * 598602757802315751965228631845818813862654355275572827000870965315364312978774591473818465233907415068826713928367086908893 := rfl
  have hBridge22 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0) = N3.frac (-68576780665231711252179314798846097732693113117701422458180563305360086223786243024632214070597887979562956982220438964673619757031980) (589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-68576780665231711252179314798846097732693113117701422458180563305360086223786243024632214070597887979562956982220438964673619757031980 : Int) * (589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 : Int) = (-137153561330463422504358629597692195465386226235402844916361126610720172447572486049264428141195775959125913964440877929347239514063960 : Int) * 1 * 589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) = N3.frac (-137153561330463422504358629597692195465386226235402844916361126610720172447572486049264428141195775959125913964440877929347239514063960) (589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (826660378061923345025524663604810866261167896163843062203031765196284628935263277075270925433296631775811917885760468426517263032873593652182041185689297571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114048117485 : Int) * (4842364229700416054412086375257163123625856199189936230309135663923175915874620711373176905519780415973782588180207955853867431640625 : Int) * (826660378061923345025524663604810866261167896163843062203031765196284628935263277075270925433296631775811917885760468426517263032873593652182041185689297571 : Int) = (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125 : Int) * 985463510291 * 838854376066970477263066041604380306434982282592344000610088202067217041992456035084917775619703624612623315827784514842799170933908080381804081 := rfl
  have hBridge32 : ((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) = N3.frac (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125) (826660378061923345025524663604810866261167896163843062203031765196284628935263277075270925433296631775811917885760468426517263032873593652182041185689297571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985463510291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114048117485 : Int) * (-114048117485 : Int) * (971138330115059862904681 : Int) = (13006973101872362725225 : Int) * 985463510291 * 985463510291 := rfl
  have hBridge37 : (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) = N3.frac (13006973101872362725225) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082P03LogY ^ 2) = (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogY) := pow_two q11EdgeS000G037082P03LogY
  have hBridge39 : (q11EdgeS000G037082P03LogY ^ 2) = N3.frac (13006973101872362725225) (971138330115059862904681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 971138330115059862904681 - (13006973101872362725225 : Int) * 1) * (971138330115059862904681 : Int) = (958131357013187500179456 : Int) * 1 * 971138330115059862904681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2)) = N3.frac (958131357013187500179456) (971138330115059862904681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (826660378061923345025524663604810866261167896163843062203031765196284628935263277075270925433296631775811917885760468426517263032873593652182041185689297571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (971138330115059862904681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (815588475153342706950455231752641784879467725948068770184851737255596848283732611205092418061960304882384507666173623633231356179581214208068617103103492096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (958131357013187500179456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125 : Int) * 971138330115059862904681 * (815588475153342706950455231752641784879467725948068770184851737255596848283732611205092418061960304882384507666173623633231356179581214208068617103103492096 : Int) = (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125 : Int) * 826660378061923345025524663604810866261167896163843062203031765196284628935263277075270925433296631775811917885760468426517263032873593652182041185689297571 * (958131357013187500179456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))) = N3.frac (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125) (815588475153342706950455231752641784879467725948068770184851737255596848283732611205092418061960304882384507666173623633231356179581214208068617103103492096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (815588475153342706950455231752641784879467725948068770184851737255596848283732611205092418061960304882384507666173623633231356179581214208068617103103492096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (407794237576671353475227615876320892439733862974034385092425868627798424141866305602546209030980152441192253833086811816615678089790607104034308551551746048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125 : Int) * (407794237576671353475227615876320892439733862974034385092425868627798424141866305602546209030980152441192253833086811816615678089790607104034308551551746048 : Int) = (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125 : Int) * 1 * 815588475153342706950455231752641784879467725948068770184851737255596848283732611205092418061960304882384507666173623633231356179581214208068617103103492096 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2)))) = N3.frac (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125) (407794237576671353475227615876320892439733862974034385092425868627798424141866305602546209030980152441192253833086811816615678089790607104034308551551746048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G037082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G037082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G037082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871415392807 : Int) * 549755813888 - (435707696403 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G037082P03LogUp - q11EdgeS000G037082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871415392806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435707696403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (871415392806 : Int) = (1 : Int) * 1099511627776 * (435707696403 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082P03LogUp - q11EdgeS000G037082P03LogDown) / q11EdgeS000G037082P03LogDown) = N3.frac (1) (871415392806) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (407794237576671353475227615876320892439733862974034385092425868627798424141866305602546209030980152441192253833086811816615678089790607104034308551551746048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-137153561330463422504358629597692195465386226235402844916361126610720172447572486049264428141195775959125913964440877929347239514063960 : Int) * 407794237576671353475227615876320892439733862974034385092425868627798424141866305602546209030980152441192253833086811816615678089790607104034308551551746048 - (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125 : Int) * 589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863) * (4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528 : Int) = (-1042945459027887245370504761909201911117056387383461374364254123294605520312239211203699147963459963409018249189980231222832581767628675661231689386238395135 : Int) * 589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 * 407794237576671353475227615876320892439733862974034385092425868627798424141866305602546209030980152441192253833086811816615678089790607104034308551551746048 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))))) = N3.frac (-1042945459027887245370504761909201911117056387383461374364254123294605520312239211203699147963459963409018249189980231222832581767628675661231689386238395135) (4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2138965899154369777787925612754597576540504690510930173881857182934657414226784401716236257238760794092709919054009881011377553457115496704281518014464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1042945459027887245370504761909201911117056387383461374364254123294605520312239211203699147963459963409018249189980231222832581767628675661231689386238395135 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528) * (2138965899154369777787925612754597576540504690510930173881857182934657414226784401716236257238760794092709919054009881011377553457115496704281518014464000000000000000000000 : Int) = (2467921215781727943578705216393295493400642476098101640487312574487999674645660248439455252515828409795490857107069788848595884236163486812494981670298590776372907581018101 : Int) * 4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))))) + ((q11EdgeS000G037082P03LogK : Rat) * L2.lo)) = N3.frac (2467921215781727943578705216393295493400642476098101640487312574487999674645660248439455252515828409795490857107069788848595884236163486812494981670298590776372907581018101) (2138965899154369777787925612754597576540504690510930173881857182934657414226784401716236257238760794092709919054009881011377553457115496704281518014464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (407794237576671353475227615876320892439733862974034385092425868627798424141866305602546209030980152441192253833086811816615678089790607104034308551551746048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-137153561330463422504358629597692195465386226235402844916361126610720172447572486049264428141195775959125913964440877929347239514063960 : Int) * 407794237576671353475227615876320892439733862974034385092425868627798424141866305602546209030980152441192253833086811816615678089790607104034308551551746048 + (552262524574034576526969779529296737011091226988929409023954322067913842867991219420502355398408661872380127296623729300953566335365206298828125 : Int) * 589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863) * (4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528 : Int) = (-1042945459015737469829876001225608575967411859169217367370497676296078525226745106660603341136208911590253258628787868422306859723007697201853654847664176385 : Int) * 589901174973743369580417489313159919000261293700685432742092767194020623703572779489428623971100545651819922874643091786867568284917863 * 407794237576671353475227615876320892439733862974034385092425868627798424141866305602546209030980152441192253833086811816615678089790607104034308551551746048 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))))) = N3.frac (-1042945459015737469829876001225608575967411859169217367370497676296078525226745106660603341136208911590253258628787868422306859723007697201853654847664176385) (4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871415392806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (498415179260376098691944863848836646315230276968264248446298283878420296173392151292000922148975741872568310240439436664752495443077408682708599340785467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1042945459015737469829876001225608575967411859169217367370497676296078525226745106660603341136208911590253258628787868422306859723007697201853654847664176385 : Int) * 871415392806 + (1 : Int) * 4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528) * (498415179260376098691944863848836646315230276968264248446298283878420296173392151292000922148975741872568310240439436664752495443077408682708599340785467392 : Int) = (-115882828778954425041835996991251524317535734310902302189661850933178752021974946747137205385078497784696012357227052115409117038847758122547149593217016633 : Int) * 4485736613343384888227503774639529816837072492714378236016684554905782665560529361628008299340781676853114792163954929982772458987696678144377394067069206528 * 871415392806 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))))) + ((q11EdgeS000G037082P03LogUp - q11EdgeS000G037082P03LogDown) / q11EdgeS000G037082P03LogDown)) = N3.frac (-115882828778954425041835996991251524317535734310902302189661850933178752021974946747137205385078497784696012357227052115409117038847758122547149593217016633) (498415179260376098691944863848836646315230276968264248446298283878420296173392151292000922148975741872568310240439436664752495443077408682708599340785467392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (498415179260376098691944863848836646315230276968264248446298283878420296173392151292000922148975741872568310240439436664752495443077408682708599340785467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (237662877683818864198658401417177508504500521167881130431317464770517490469642711301804028582084532676967768783778875667930839273012832967142390890496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-115882828778954425041835996991251524317535734310902302189661850933178752021974946747137205385078497784696012357227052115409117038847758122547149593217016633 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 498415179260376098691944863848836646315230276968264248446298283878420296173392151292000922148975741872568310240439436664752495443077408682708599340785467392) * (237662877683818864198658401417177508504500521167881130431317464770517490469642711301804028582084532676967768783778875667930839273012832967142390890496000000000000000000000 : Int) = (274213468421108444019684318128387524955104931522406777585465121274210771045101681864239180170321418090896786400340607291394727167551543506732006272479728541805519033404531 : Int) * 498415179260376098691944863848836646315230276968264248446298283878420296173392151292000922148975741872568310240439436664752495443077408682708599340785467392 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))))) + ((q11EdgeS000G037082P03LogUp - q11EdgeS000G037082P03LogDown) / q11EdgeS000G037082P03LogDown)) + ((q11EdgeS000G037082P03LogK : Rat) * L2.hi)) = N3.frac (274213468421108444019684318128387524955104931522406777585465121274210771045101681864239180170321418090896786400340607291394727167551543506732006272479728541805519033404531) (237662877683818864198658401417177508504500521167881130431317464770517490469642711301804028582084532676967768783778875667930839273012832967142390890496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2138965899154369777787925612754597576540504690510930173881857182934657414226784401716236257238760794092709919054009881011377553457115496704281518014464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268607449169 : Int) * 2138965899154369777787925612754597576540504690510930173881857182934657414226784401716236257238760794092709919054009881011377553457115496704281518014464000000000000000000000 ≤ (2467921215781727943578705216393295493400642476098101640487312574487999674645660248439455252515828409795490857107069788848595884236163486812494981670298590776372907581018101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1391093602881592202523324609746583581879980593964527039917832180673925437369744409375571670828161452947777163787385530502946083823264102940990209708259215591222829830373376 rfl
  have hInt115 : (2467921215781727943578705216393295493400642476098101640487312574487999674645660248439455252515828409795490857107069788848595884236163486812494981670298590776372907581018101 : Int) * 1099511627776 < ((1268607449169 : Int)+1) * 2138965899154369777787925612754597576540504690510930173881857182934657414226784401716236257238760794092709919054009881011377553457115496704281518014464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747872296272777575264601003008013994660524096546403133964025002260731976857039992340664586410599341144932755266624350508431469633851393763291308306204784408777170169626623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))))) + ((q11EdgeS000G037082P03LogK : Rat) * L2.lo))) = N3.frac (1268607449169) 1099511627776 := root129_rdn_cert (1268607449169 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (237662877683818864198658401417177508504500521167881130431317464770517490469642711301804028582084532676967768783778875667930839273012832967142390890496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268607449174 : Int)-1) * 237662877683818864198658401417177508504500521167881130431317464770517490469642711301804028582084532676967768783778875667930839273012832967142390890496000000000000000000000 < (274213468421108444019684318128387524955104931522406777585465121274210771045101681864239180170321418090896786400340607291394727167551543506732006272479728541805519033404531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211562193863549860372546028277324429851718066456192193989246721637021160711652380212400283852733577518904683018132216220147720527362000183825992203385098439165998903853055 rfl
  have hInt119 : (274213468421108444019684318128387524955104931522406777585465121274210771045101681864239180170321418090896786400340607291394727167551543506732006272479728541805519033404531 : Int) * 1099511627776 ≤ (1268607449174 : Int) * 237662877683818864198658401417177508504500521167881130431317464770517490469642711301804028582084532676967768783778875667930839273012832967142390890496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26100683820269003826112373139853078652782454711688936442070743133496329757990331089403744729350955158063085765646659447783118745650832783316398687110901560834001096146944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))))) + ((q11EdgeS000G037082P03LogUp - q11EdgeS000G037082P03LogDown) / q11EdgeS000G037082P03LogDown)) + ((q11EdgeS000G037082P03LogK : Rat) * L2.hi))) = N3.frac (1268607449174) 1099511627776 := root129_rup_cert (1268607449174 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082P03LogPositive.lo = N3.frac (1268607449169) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G037082P03LogPositive.hi = N3.frac (634303724587) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268607449169 : Int) * 1099511627776 = (1268607449169 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))))) + ((q11EdgeS000G037082P03LogK : Rat) * L2.lo))) = q11EdgeS000G037082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268607449174 : Int) * 549755813888 = (634303724587 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082P03LogY * q11EdgeS000G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P03LogY) * q11EdgeS000G037082P03LogP6) / ((1 : Rat) - (q11EdgeS000G037082P03LogY ^ 2))))) + ((q11EdgeS000G037082P03LogUp - q11EdgeS000G037082P03LogDown) / q11EdgeS000G037082P03LogDown)) + ((q11EdgeS000G037082P03LogK : Rat) * L2.hi))) = q11EdgeS000G037082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082P03LogValue : QI := ⟨((1268607449169 : Rat) / 1099511627776), ((634303724587 : Rat) / 549755813888)⟩
theorem q11EdgeS000G037082P03LogValue_exact : logI q11EdgeS000G037082P03LogArgument = q11EdgeS000G037082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082P03LogArgument q11EdgeS000G037082P03LogK q11EdgeS000G037082P03LogPositive q11EdgeS000G037082P03LogValue q11EdgeS000G037082P03LogK_exact q11EdgeS000G037082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P03LogArgument = N3.frac (310101654851066003110035225009904722906721) (97817980413244584223120085508584626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97817980413244584223120085508584626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97817980413244584223120085508584626562499 rfl
  have hInt7 : (0 : Int) * 97817980413244584223120085508584626562500 < (310101654851066003110035225009904722906721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310101654851066003110035225009904722906720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P03LogPositive.lo = N3.frac (1268607449169) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082P03LogPositive.hi = N3.frac (634303724587) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G037082P03LogValue.lo = N3.frac (1268607449169) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082P03LogValue.hi = N3.frac (634303724587) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268607449169 : Int) * 1099511627776 = (1268607449169 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082P03LogPositive.lo = q11EdgeS000G037082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634303724587 : Int) * 549755813888 = (634303724587 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G037082P03LogPositive.hi = q11EdgeS000G037082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082P03AtanMagnitude : Rat := ((556486985518482863439 : Rat) / 20588584206250000000)
def q11EdgeS000G037082P03AtanReduced : Rat := ((20588584206250000000 : Rat) / 556486985518482863439)
def q11EdgeS000G037082P03AtanRatio : Rat := ((20588584206250000000 : Rat) / 556486985518482863439)
def q11EdgeS000G037082P03AtanDown : Rat := ((5084887051 : Rat) / 137438953472)
def q11EdgeS000G037082P03AtanUp : Rat := ((40679096409 : Rat) / 1099511627776)
def q11EdgeS000G037082P03AtanIndex : Nat := 0
theorem q11EdgeS000G037082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082P03AtanArgument = q11EdgeS000G037082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082P03AtanArgument = N3.frac (556486985518482863439) (20588584206250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20588584206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20588584206249999999 rfl
  have hInt5 : (0 : Int) * 20588584206250000000 ≤ (556486985518482863439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556486985518482863439 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082P03AtanMagnitude = N3.frac (556486985518482863439) (20588584206250000000) := rfl
  have hInt8 : (20588584206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20588584206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556486985518482863439 : Int) * 20588584206250000000 = (556486985518482863439 : Int) * 20588584206250000000 := rfl
  have hBridge11 : q11EdgeS000G037082P03AtanArgument = q11EdgeS000G037082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082P03AtanMagnitude = q11EdgeS000G037082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G037082P03AtanMagnitude = N3.frac (556486985518482863439) (20588584206250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20588584206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20588584206249999999 rfl
  have hInt5 : (1 : Int) * 20588584206250000000 < (556486985518482863439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535898401312232863438 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (20588584206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 20588584206250000000 * (556486985518482863439 : Int) = (20588584206250000000 : Int) * 1 * (556486985518482863439 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082P03AtanMagnitude) = N3.frac (20588584206250000000) (556486985518482863439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082P03AtanReduced = N3.frac (20588584206250000000) (556486985518482863439) := rfl
  have hInt14 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (20588584206250000000 : Int) * 556486985518482863439 = (20588584206250000000 : Int) * 556486985518482863439 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082P03AtanMagnitude) = q11EdgeS000G037082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082P03AtanIndex_exact : atIdx q11EdgeS000G037082P03AtanReduced = q11EdgeS000G037082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G037082P03AtanReduced = N3.frac (20588584206250000000) (556486985518482863439) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556486985518482863439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556486985518482863438 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (20588584206250000000 : Int) * 8 < (1 : Int) * 556486985518482863439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391778311868482863438 rfl
  have hBridge13 : q11EdgeS000G037082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082P03AtanIndex]
theorem q11EdgeS000G037082P03AtanRatio_exact : (q11EdgeS000G037082P03AtanReduced - (q11EdgeS000G037082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082P03AtanReduced * ((q11EdgeS000G037082P03AtanIndex : Rat) / 4)) = q11EdgeS000G037082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G037082P03AtanReduced = N3.frac (20588584206250000000) (556486985518482863439) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((20588584206250000000 : Int) * 1 - (0 : Int) * 556486985518482863439) * (556486985518482863439 : Int) = (20588584206250000000 : Int) * 556486985518482863439 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082P03AtanReduced - ((q11EdgeS000G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (20588584206250000000) (556486985518482863439) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20588584206250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556486985518482863439 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082P03AtanReduced * ((q11EdgeS000G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082P03AtanReduced * ((q11EdgeS000G037082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20588584206250000000 : Int) * 1 * (556486985518482863439 : Int) = (20588584206250000000 : Int) * 556486985518482863439 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P03AtanReduced - ((q11EdgeS000G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P03AtanReduced * ((q11EdgeS000G037082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20588584206250000000) (556486985518482863439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082P03AtanRatio = N3.frac (20588584206250000000) (556486985518482863439) := rfl
  have hInt35 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556486985518482863439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20588584206250000000 : Int) * 556486985518482863439 = (20588584206250000000 : Int) * 556486985518482863439 := rfl
  have hBridge38 : ((q11EdgeS000G037082P03AtanReduced - ((q11EdgeS000G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P03AtanReduced * ((q11EdgeS000G037082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082P03AtanDown_exact : rdn q11EdgeS000G037082P03AtanRatio = q11EdgeS000G037082P03AtanDown := by
  have hBridge1 : q11EdgeS000G037082P03AtanRatio = N3.frac (20588584206250000000) (556486985518482863439) := rfl
  have hInt2 : 0 < (556486985518482863439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40679096408 : Int) * 556486985518482863439 ≤ (20588584206250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 513518145069020572888 rfl
  have hInt4 : (20588584206250000000 : Int) * 1099511627776 < ((40679096408 : Int)+1) * 556486985518482863439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42968840449462290550 rfl
  have hBridge5 : (rdn q11EdgeS000G037082P03AtanRatio) = N3.frac (40679096408) 1099511627776 := root129_rdn_cert (40679096408 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40679096408 : Int) * 137438953472 = (5084887051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082P03AtanRatio) = q11EdgeS000G037082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082P03AtanUp_exact : rup q11EdgeS000G037082P03AtanRatio = q11EdgeS000G037082P03AtanUp := by
  have hBridge1 : q11EdgeS000G037082P03AtanRatio = N3.frac (20588584206250000000) (556486985518482863439) := rfl
  have hInt2 : 0 < (556486985518482863439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40679096409 : Int)-1) * 556486985518482863439 < (20588584206250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513518145069020572887 rfl
  have hInt4 : (20588584206250000000 : Int) * 1099511627776 ≤ (40679096409 : Int) * 556486985518482863439 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42968840449462290551 rfl
  have hBridge5 : (rup q11EdgeS000G037082P03AtanRatio) = N3.frac (40679096409) 1099511627776 := root129_rup_cert (40679096409 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P03AtanUp = N3.frac (40679096409) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40679096409 : Int) * 1099511627776 = (40679096409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082P03AtanRatio) = q11EdgeS000G037082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082P03AtanH0 : Rat := ((8329205871921279735895520290903941098598431098614927739823400278869698751233664351003534242106410883195310673736957 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G037082P03AtanH1 : Rat := ((146927883654801721936884489392378056200881516296664122211036483868622969484836766199383437403 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G037082P03AtanH2 : Rat := ((4666248867157252208583518164627743351551717634544694436268325439022477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G037082P03AtanH3 : Rat := ((35286815136878280438829300383577599721935303439 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G037082P03AtanH4 : Rat := ((207551420559371542113215 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G037082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P03AtanP1 : Rat := ((25856076321427476601 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G037082P03AtanP2 : Rat := ((668536682739482630282978066086402513201 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G037082P03AtanP3 : Rat := ((17285735492586010037431796107190912293499434732182021109801 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G037082P03AtanP4 : Rat := ((446941296168311652638864315250592152147565539450970785433782292819448979266401 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G037082P03AtanP5 : Rat := ((11556148264925587898476680975061469324354614238831153232946422452345576646186055603340441572983001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G037082P03AtanP6 : Rat := ((298796651519647711069749500762725593177893852500572496836990334228685313115580638828016754519802741701077187698259601 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G037082P03AtanH6_exact : hsum (-q11EdgeS000G037082P03AtanDown ^ 2) 6 0 = q11EdgeS000G037082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge8 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (-25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082P03AtanH5_exact : hsum (-q11EdgeS000G037082P03AtanDown ^ 2) 5 1 = q11EdgeS000G037082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge8 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (-25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25856076321427476601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH6)) = q11EdgeS000G037082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P03AtanDown ^ 2) 5 0 q11EdgeS000G037082P03AtanH6 q11EdgeS000G037082P03AtanH5 q11EdgeS000G037082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c9c615e001c7468f : q11EdgeS000G037082P03AtanH4 = N3.frac (207551420559371542113215) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanH4_exact : hsum (-q11EdgeS000G037082P03AtanDown ^ 2) 4 2 = q11EdgeS000G037082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge8 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (-25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P03AtanH4 = N3.frac (207551420559371542113215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c9c615e001c7468f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25856076321427476601 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-25856076321427476601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH5) = N3.frac (-25856076321427476601) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-25856076321427476601 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207551420559371542113215 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH5)) = N3.frac (207551420559371542113215) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207551420559371542113215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207551420559371542113215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH5)) = q11EdgeS000G037082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P03AtanDown ^ 2) 4 1 q11EdgeS000G037082P03AtanH5 q11EdgeS000G037082P03AtanH4 q11EdgeS000G037082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_504a2f551d35d604 : q11EdgeS000G037082P03AtanH3 = N3.frac (35286815136878280438829300383577599721935303439) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanH3_exact : hsum (-q11EdgeS000G037082P03AtanDown ^ 2) 3 3 = q11EdgeS000G037082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge8 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (-25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P03AtanH3 = N3.frac (35286815136878280438829300383577599721935303439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_504a2f551d35d604
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P03AtanH4 = N3.frac (207551420559371542113215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c9c615e001c7468f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-25856076321427476601 : Int) * (207551420559371542113215 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5366465370603802480468194328200700505382215 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH4) = N3.frac (-5366465370603802480468194328200700505382215) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5366465370603802480468194328200700505382215 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35286815136878280438829300383577599721935303439 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH4)) = N3.frac (35286815136878280438829300383577599721935303439) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35286815136878280438829300383577599721935303439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35286815136878280438829300383577599721935303439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH4)) = q11EdgeS000G037082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P03AtanDown ^ 2) 3 2 q11EdgeS000G037082P03AtanH4 q11EdgeS000G037082P03AtanH3 q11EdgeS000G037082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3ec8c39334a3ed11 : q11EdgeS000G037082P03AtanH2 = N3.frac (4666248867157252208583518164627743351551717634544694436268325439022477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanH2_exact : hsum (-q11EdgeS000G037082P03AtanDown ^ 2) 2 4 = q11EdgeS000G037082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge8 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (-25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P03AtanH2 = N3.frac (4666248867157252208583518164627743351551717634544694436268325439022477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3ec8c39334a3ed11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P03AtanH3 = N3.frac (35286815136878280438829300383577599721935303439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_504a2f551d35d604
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-25856076321427476601 : Int) * (35286815136878280438829300383577599721935303439 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-912378585319227168508439839681532531183527332091949216575007330839 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH3) = N3.frac (-912378585319227168508439839681532531183527332091949216575007330839) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-912378585319227168508439839681532531183527332091949216575007330839 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666248867157252208583518164627743351551717634544694436268325439022477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH3)) = N3.frac (4666248867157252208583518164627743351551717634544694436268325439022477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666248867157252208583518164627743351551717634544694436268325439022477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666248867157252208583518164627743351551717634544694436268325439022477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH3)) = q11EdgeS000G037082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P03AtanDown ^ 2) 2 3 q11EdgeS000G037082P03AtanH3 q11EdgeS000G037082P03AtanH2 q11EdgeS000G037082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d01935fb8ab520df : q11EdgeS000G037082P03AtanH1 = N3.frac (146927883654801721936884489392378056200881516296664122211036483868622969484836766199383437403) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanH1_exact : hsum (-q11EdgeS000G037082P03AtanDown ^ 2) 1 5 = q11EdgeS000G037082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge8 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (-25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P03AtanH1 = N3.frac (146927883654801721936884489392378056200881516296664122211036483868622969484836766199383437403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d01935fb8ab520df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P03AtanH2 = N3.frac (4666248867157252208583518164627743351551717634544694436268325439022477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3ec8c39334a3ed11
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25856076321427476601 : Int) * (4666248867157252208583518164627743351551717634544694436268325439022477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-120650886843992415618933739673929800021358371095650881759904819146430591829102278230560677 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH2) = N3.frac (-120650886843992415618933739673929800021358371095650881759904819146430591829102278230560677) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-120650886843992415618933739673929800021358371095650881759904819146430591829102278230560677 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146927883654801721936884489392378056200881516296664122211036483868622969484836766199383437403 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH2)) = N3.frac (146927883654801721936884489392378056200881516296664122211036483868622969484836766199383437403) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146927883654801721936884489392378056200881516296664122211036483868622969484836766199383437403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146927883654801721936884489392378056200881516296664122211036483868622969484836766199383437403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH2)) = q11EdgeS000G037082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P03AtanDown ^ 2) 1 4 q11EdgeS000G037082P03AtanH2 q11EdgeS000G037082P03AtanH1 q11EdgeS000G037082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87e64cf3c822fb7a : q11EdgeS000G037082P03AtanH0 = N3.frac (8329205871921279735895520290903941098598431098614927739823400278869698751233664351003534242106410883195310673736957) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanH0_exact : hsum (-q11EdgeS000G037082P03AtanDown ^ 2) 0 6 = q11EdgeS000G037082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge8 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (-25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P03AtanH0 = N3.frac (8329205871921279735895520290903941098598431098614927739823400278869698751233664351003534242106410883195310673736957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_87e64cf3c822fb7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P03AtanH1 = N3.frac (146927883654801721936884489392378056200881516296664122211036483868622969484836766199383437403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d01935fb8ab520df
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25856076321427476601 : Int) * (146927883654801721936884489392378056200881516296664122211036483868622969484836766199383437403 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3798978573524369972819183400112968454870694119616492625381254682024023316984743756623996002490038154479730707203 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH1) = N3.frac (-3798978573524369972819183400112968454870694119616492625381254682024023316984743756623996002490038154479730707203) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3798978573524369972819183400112968454870694119616492625381254682024023316984743756623996002490038154479730707203 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329205871921279735895520290903941098598431098614927739823400278869698751233664351003534242106410883195310673736957 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH1)) = N3.frac (8329205871921279735895520290903941098598431098614927739823400278869698751233664351003534242106410883195310673736957) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329205871921279735895520290903941098598431098614927739823400278869698751233664351003534242106410883195310673736957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329205871921279735895520290903941098598431098614927739823400278869698751233664351003534242106410883195310673736957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P03AtanDown ^ 2)) * q11EdgeS000G037082P03AtanH1)) = q11EdgeS000G037082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P03AtanDown ^ 2) 0 5 q11EdgeS000G037082P03AtanH1 q11EdgeS000G037082P03AtanH0 q11EdgeS000G037082P03AtanH1_exact hBridge33
theorem q11EdgeS000G037082P03AtanP0_exact : (q11EdgeS000G037082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4954c6b187b2aec9 : q11EdgeS000G037082P03AtanP1 = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanP1_exact : (q11EdgeS000G037082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G037082P03AtanP1 = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4954c6b187b2aec9
  have hBridge2 : q11EdgeS000G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge10 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25856076321427476601 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P03AtanP0 * (q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25856076321427476601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (25856076321427476601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P03AtanP0 * (q11EdgeS000G037082P03AtanDown ^ 2)) = q11EdgeS000G037082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03AtanDown ^ 2) 0 q11EdgeS000G037082P03AtanP0 q11EdgeS000G037082P03AtanP1 q11EdgeS000G037082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_101c5c72d5d739ca : q11EdgeS000G037082P03AtanP2 = N3.frac (668536682739482630282978066086402513201) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanP2_exact : (q11EdgeS000G037082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G037082P03AtanP2 = N3.frac (668536682739482630282978066086402513201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_101c5c72d5d739ca
  have hBridge2 : q11EdgeS000G037082P03AtanP1 = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4954c6b187b2aec9
  have hBridge3 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge10 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25856076321427476601 : Int) * (25856076321427476601 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (668536682739482630282978066086402513201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P03AtanP1 * (q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (668536682739482630282978066086402513201) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (668536682739482630282978066086402513201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (668536682739482630282978066086402513201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P03AtanP1 * (q11EdgeS000G037082P03AtanDown ^ 2)) = q11EdgeS000G037082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03AtanDown ^ 2) 1 q11EdgeS000G037082P03AtanP1 q11EdgeS000G037082P03AtanP2 q11EdgeS000G037082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_71e21383d1269bec : q11EdgeS000G037082P03AtanP3 = N3.frac (17285735492586010037431796107190912293499434732182021109801) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanP3_exact : (q11EdgeS000G037082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G037082P03AtanP3 = N3.frac (17285735492586010037431796107190912293499434732182021109801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_71e21383d1269bec
  have hBridge2 : q11EdgeS000G037082P03AtanP2 = N3.frac (668536682739482630282978066086402513201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_101c5c72d5d739ca
  have hBridge3 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge10 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (668536682739482630282978066086402513201 : Int) * (25856076321427476601 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (17285735492586010037431796107190912293499434732182021109801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P03AtanP2 * (q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (17285735492586010037431796107190912293499434732182021109801) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17285735492586010037431796107190912293499434732182021109801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (17285735492586010037431796107190912293499434732182021109801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P03AtanP2 * (q11EdgeS000G037082P03AtanDown ^ 2)) = q11EdgeS000G037082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03AtanDown ^ 2) 2 q11EdgeS000G037082P03AtanP2 q11EdgeS000G037082P03AtanP3 q11EdgeS000G037082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f6dabfdb824afc57 : q11EdgeS000G037082P03AtanP4 = N3.frac (446941296168311652638864315250592152147565539450970785433782292819448979266401) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanP4_exact : (q11EdgeS000G037082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G037082P03AtanP4 = N3.frac (446941296168311652638864315250592152147565539450970785433782292819448979266401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f6dabfdb824afc57
  have hBridge2 : q11EdgeS000G037082P03AtanP3 = N3.frac (17285735492586010037431796107190912293499434732182021109801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_71e21383d1269bec
  have hBridge3 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge10 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17285735492586010037431796107190912293499434732182021109801 : Int) * (25856076321427476601 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (446941296168311652638864315250592152147565539450970785433782292819448979266401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P03AtanP3 * (q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (446941296168311652638864315250592152147565539450970785433782292819448979266401) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446941296168311652638864315250592152147565539450970785433782292819448979266401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (446941296168311652638864315250592152147565539450970785433782292819448979266401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P03AtanP3 * (q11EdgeS000G037082P03AtanDown ^ 2)) = q11EdgeS000G037082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03AtanDown ^ 2) 3 q11EdgeS000G037082P03AtanP3 q11EdgeS000G037082P03AtanP4 q11EdgeS000G037082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a2ea23059dd8a16 : q11EdgeS000G037082P03AtanP5 = N3.frac (11556148264925587898476680975061469324354614238831153232946422452345576646186055603340441572983001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanP5_exact : (q11EdgeS000G037082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G037082P03AtanP5 = N3.frac (11556148264925587898476680975061469324354614238831153232946422452345576646186055603340441572983001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9a2ea23059dd8a16
  have hBridge2 : q11EdgeS000G037082P03AtanP4 = N3.frac (446941296168311652638864315250592152147565539450970785433782292819448979266401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f6dabfdb824afc57
  have hBridge3 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge10 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446941296168311652638864315250592152147565539450970785433782292819448979266401 : Int) * (25856076321427476601 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (11556148264925587898476680975061469324354614238831153232946422452345576646186055603340441572983001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P03AtanP4 * (q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (11556148264925587898476680975061469324354614238831153232946422452345576646186055603340441572983001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11556148264925587898476680975061469324354614238831153232946422452345576646186055603340441572983001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (11556148264925587898476680975061469324354614238831153232946422452345576646186055603340441572983001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P03AtanP4 * (q11EdgeS000G037082P03AtanDown ^ 2)) = q11EdgeS000G037082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03AtanDown ^ 2) 4 q11EdgeS000G037082P03AtanP4 q11EdgeS000G037082P03AtanP5 q11EdgeS000G037082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2eb0aa8c9633d24e : q11EdgeS000G037082P03AtanP6 = N3.frac (298796651519647711069749500762725593177893852500572496836990334228685313115580638828016754519802741701077187698259601) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanP6_exact : (q11EdgeS000G037082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G037082P03AtanP6 = N3.frac (298796651519647711069749500762725593177893852500572496836990334228685313115580638828016754519802741701077187698259601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2eb0aa8c9633d24e
  have hBridge2 : q11EdgeS000G037082P03AtanP5 = N3.frac (11556148264925587898476680975061469324354614238831153232946422452345576646186055603340441572983001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9a2ea23059dd8a16
  have hBridge3 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5084887051 : Int) * (5084887051 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25856076321427476601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P03AtanDown ^ 2) = (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanDown) := pow_two q11EdgeS000G037082P03AtanDown
  have hBridge10 : (q11EdgeS000G037082P03AtanDown ^ 2) = N3.frac (25856076321427476601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11556148264925587898476680975061469324354614238831153232946422452345576646186055603340441572983001 : Int) * (25856076321427476601 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (298796651519647711069749500762725593177893852500572496836990334228685313115580638828016754519802741701077187698259601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P03AtanP5 * (q11EdgeS000G037082P03AtanDown ^ 2)) = N3.frac (298796651519647711069749500762725593177893852500572496836990334228685313115580638828016754519802741701077187698259601) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298796651519647711069749500762725593177893852500572496836990334228685313115580638828016754519802741701077187698259601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (298796651519647711069749500762725593177893852500572496836990334228685313115580638828016754519802741701077187698259601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P03AtanP5 * (q11EdgeS000G037082P03AtanDown ^ 2)) = q11EdgeS000G037082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P03AtanDown ^ 2) 5 q11EdgeS000G037082P03AtanP5 q11EdgeS000G037082P03AtanP6 q11EdgeS000G037082P03AtanP5_exact hBridge19
def q11EdgeS000G037082P03AtanSeries : QI := ⟨((10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Rat) / (45045 * 2 ^ 481)), ((10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G037082P03AtanShifted : QI := ⟨((10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Rat) / (45045 * 2 ^ 481)), ((10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G037082P03AtanPositive : QI := ⟨((8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G037082P03AtanValue : QI := ⟨((843224137591 : Rat) / 549755813888), ((105403017199 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_4376a583969db0bf : q11EdgeS000G037082P03AtanSeries.lo = N3.frac (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_150f3c2b689d5735 : q11EdgeS000G037082P03AtanSeries.hi = N3.frac (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanSeries_exact : atser q11EdgeS000G037082P03AtanRatio = q11EdgeS000G037082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082P03AtanRatio q11EdgeS000G037082P03AtanDown q11EdgeS000G037082P03AtanUp q11EdgeS000G037082P03AtanH0 q11EdgeS000G037082P03AtanP6 q11EdgeS000G037082P03AtanSeries
    q11EdgeS000G037082P03AtanDown_exact q11EdgeS000G037082P03AtanUp_exact q11EdgeS000G037082P03AtanH0_exact q11EdgeS000G037082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P03AtanDown = N3.frac (5084887051) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G037082P03AtanUp = N3.frac (40679096409) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082P03AtanH0 = N3.frac (8329205871921279735895520290903941098598431098614927739823400278869698751233664351003534242106410883195310673736957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_87e64cf3c822fb7a
  have hBridge7 : q11EdgeS000G037082P03AtanP6 = N3.frac (298796651519647711069749500762725593177893852500572496836990334228685313115580638828016754519802741701077187698259601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2eb0aa8c9633d24e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5084887051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5084887051 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5084887051 : Int) * (8329205871921279735895520290903941098598431098614927739823400278869698751233664351003534242106410883195310673736957 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (42353071083245679820403831016125203177129876542262750099528705104814320096418930133698190122921987664045308748807138429443807 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanH0) = N3.frac (42353071083245679820403831016125203177129876542262750099528705104814320096418930133698190122921987664045308748807138429443807) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5084887051 : Int) * (298796651519647711069749500762725593177893852500572496836990334228685313115580638828016754519802741701077187698259601 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1519347224194416118100358594242097992216566390032665059253150608331604021415296456722890211068790684350105104478376740361326651 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanP6) = N3.frac (1519347224194416118100358594242097992216566390032665059253150608331604021415296456722890211068790684350105104478376740361326651) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1519347224194416118100358594242097992216566390032665059253150608331604021415296456722890211068790684350105104478376740361326651 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1519347224194416118100358594242097992216566390032665059253150608331604021415296456722890211068790684350105104478376740361326651 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanP6) / (13 : Rat)) = N3.frac (1519347224194416118100358594242097992216566390032665059253150608331604021415296456722890211068790684350105104478376740361326651) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((42353071083245679820403831016125203177129876542262750099528705104814320096418930133698190122921987664045308748807138429443807 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1519347224194416118100358594242097992216566390032665059253150608331604021415296456722890211068790684350105104478376740361326651 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanH0) - ((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanP6) / (13 : Rat))) = N3.frac (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((42353071083245679820403831016125203177129876542262750099528705104814320096418930133698190122921987664045308748807138429443807 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1519347224194416118100358594242097992216566390032665059253150608331604021415296456722890211068790684350105104478376740361326651 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10400349613165978742083132865670180216473714809356871793930735350678366290301096185230027511376517586522357075160044933252670581937301547912813440659 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanH0) + ((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanP6) / (13 : Rat))) = N3.frac (10400349613165978742083132865670180216473714809356871793930735350678366290301096185230027511376517586522357075160044933252670581937301547912813440659) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40679096409 : Int) * 137438953472 - (5084887051 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G037082P03AtanUp - q11EdgeS000G037082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10400349613165978742083132865670180216473714809356871793930735350678366290301096185230027511376517586522357075160044933252670581937301547912813440659 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanH0) + ((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P03AtanUp - q11EdgeS000G037082P03AtanDown)) = N3.frac (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082P03AtanSeries.lo = N3.frac (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4376a583969db0bf
  have hBridge52 : q11EdgeS000G037082P03AtanSeries.hi = N3.frac (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_150f3c2b689d5735
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanH0) - ((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanP6) / (13 : Rat))) = q11EdgeS000G037082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanH0) + ((q11EdgeS000G037082P03AtanDown * q11EdgeS000G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P03AtanUp - q11EdgeS000G037082P03AtanDown)) = q11EdgeS000G037082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eabb3238e217dfa6 : q11EdgeS000G037082P03AtanShifted.lo = N3.frac (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87bc4b44dee3c1a8 : q11EdgeS000G037082P03AtanShifted.hi = N3.frac (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanShifted_exact : atanS q11EdgeS000G037082P03AtanReduced = q11EdgeS000G037082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082P03AtanReduced q11EdgeS000G037082P03AtanRatio q11EdgeS000G037082P03AtanIndex q11EdgeS000G037082P03AtanSeries q11EdgeS000G037082P03AtanShifted
    q11EdgeS000G037082P03AtanIndex_exact q11EdgeS000G037082P03AtanRatio_exact q11EdgeS000G037082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P03AtanSeries.lo = N3.frac (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4376a583969db0bf
  have hBridge5 : q11EdgeS000G037082P03AtanSeries.hi = N3.frac (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_150f3c2b689d5735
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082P03AtanSeries.lo) = N3.frac (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082P03AtanSeries.hi) = N3.frac (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082P03AtanShifted.lo = N3.frac (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eabb3238e217dfa6
  have hBridge17 : q11EdgeS000G037082P03AtanShifted.hi = N3.frac (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87bc4b44dee3c1a8
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082P03AtanSeries.lo) = q11EdgeS000G037082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082P03AtanSeries.hi) = q11EdgeS000G037082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c98b1ef5a8dc3063 : q11EdgeS000G037082P03AtanPositive.lo = N3.frac (8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01630c46f642736b : q11EdgeS000G037082P03AtanPositive.hi = N3.frac (8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P03AtanPositive_exact : atanP q11EdgeS000G037082P03AtanMagnitude = q11EdgeS000G037082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082P03AtanMagnitude q11EdgeS000G037082P03AtanReduced q11EdgeS000G037082P03AtanShifted q11EdgeS000G037082P03AtanPositive
    q11EdgeS000G037082P03AtanReduced_exact q11EdgeS000G037082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P03AtanMagnitude = N3.frac (556486985518482863439) (20588584206250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20588584206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20588584206249999999 rfl
  have hInt7 : (1 : Int) * 20588584206250000000 < (556486985518482863439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535898401312232863438 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082P03AtanShifted.lo = N3.frac (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eabb3238e217dfa6
  have hBridge24 : q11EdgeS000G037082P03AtanShifted.hi = N3.frac (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87bc4b44dee3c1a8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10400349613421763510332317337426385614335552030059682536838237241501645399848689128457121335253300991830181136181017962828875738070239564556258340499 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P03AtanShifted.hi) = N3.frac (8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10400349613165978731554056602002876518038229751259132707869930267751997429676762469492011642968513141432727912453325490706442207902150737208819749229 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P03AtanShifted.lo) = N3.frac (8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082P03AtanPositive.lo = N3.frac (8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c98b1ef5a8dc3063
  have hBridge46 : q11EdgeS000G037082P03AtanPositive.hi = N3.frac (8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01630c46f642736b
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P03AtanShifted.hi) = q11EdgeS000G037082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P03AtanShifted.lo) = q11EdgeS000G037082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082P03AtanValue_exact : atanI q11EdgeS000G037082P03AtanArgument = q11EdgeS000G037082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082P03AtanArgument q11EdgeS000G037082P03AtanMagnitude q11EdgeS000G037082P03AtanPositive q11EdgeS000G037082P03AtanValue
    q11EdgeS000G037082P03AtanMagnitude_exact q11EdgeS000G037082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P03AtanArgument = N3.frac (556486985518482863439) (20588584206250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20588584206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20588584206249999999 rfl
  have hInt7 : (0 : Int) * 20588584206250000000 ≤ (556486985518482863439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556486985518482863439 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P03AtanPositive.lo = N3.frac (8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c98b1ef5a8dc3063
  have hBridge10 : q11EdgeS000G037082P03AtanPositive.hi = N3.frac (8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01630c46f642736b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686448275182 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3850044388362109479978399920493527693159293615409559227147442572772450314358988720533620004274979029847524867068999430459779120494454546539051577393967892858404864 rfl
  have hInt13 : (8227687477719275184515011507262875228055256965911515535153884322057047279611693629715065335272141632029601396514497806434762116682975872872665282446636764850512889 : Int) * 1099511627776 < ((1686448275182 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1514150994671027653146296704873948817554115935689974826290771738687086046386873948774820715806159422335031442148978525485253154303883039353505222606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G037082P03AtanPositive.lo) = N3.frac (1686448275182) 1099511627776 := root129_rdn_cert (1686448275182 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686448275184 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3850044638662818911538874885256097277477031575835182432641416349187849255811172636979166449504419069898816342588416838410613729911510590459006683411404597911093247 rfl
  have hInt17 : (8227687477724153892022802117956107722350818999583102174394011179950286953704490602207824246253055772234615532024992847910656616867830884633962377400454807760444423 : Int) * 1099511627776 ≤ (1686448275184 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1514150744370318221585821740111379233236377975264351620796797962271687104934690032329274270576719382283739966629561117534418544886826995433550116588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G037082P03AtanPositive.hi) = N3.frac (1686448275184) 1099511627776 := root129_rup_cert (1686448275184 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082P03AtanValue.lo = N3.frac (843224137591) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G037082P03AtanValue.hi = N3.frac (105403017199) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686448275182 : Int) * 549755813888 = (843224137591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082P03AtanPositive.lo) = q11EdgeS000G037082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686448275184 : Int) * 68719476736 = (105403017199 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082P03AtanPositive.hi) = q11EdgeS000G037082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082P03 : EV := ⟨⟨((-716720554463 : Rat) / 1099511627776), ((-716720554457 : Rat) / 1099511627776)⟩, ⟨((1268607449169 : Rat) / 2199023255552), ((634303724587 : Rat) / 1099511627776)⟩, ⟨((843224137591 : Rat) / 549755813888), ((105403017199 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G037082P03AtU_exact : edge q11EdgeS000G037082P03U q11EdgeS000G037082Y = q11EdgeS000G037082P03 := by
  refine q11Edge082_exact q11EdgeS000G037082P03U q11EdgeS000G037082Y q11EdgeS000G037082P03LogArgument q11EdgeS000G037082P03AtanArgument q11EdgeS000G037082P03LogValue q11EdgeS000G037082P03AtanValue q11EdgeS000G037082P03
    q11EdgeS000G037082P03LogArgument_exact q11EdgeS000G037082P03AtanArgument_exact q11EdgeS000G037082P03LogValue_exact q11EdgeS000G037082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P03U = N3.frac (556486985518482863439) (312758661611864211250) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (312758661611864211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312758661611864211249 rfl
  have hInt18 : (0 : Int) * 312758661611864211250 ≤ (556486985518482863439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556486985518482863439 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082P03LogValue.lo = N3.frac (1268607449169) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082P03LogValue.hi = N3.frac (634303724587) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268607449169 : Int) * (2199023255552 : Int) = (1268607449169 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.lo) = N3.frac (1268607449169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (634303724587 : Int) * (1099511627776 : Int) = (634303724587 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.hi) = N3.frac (634303724587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082P03AtanValue.lo = N3.frac (843224137591) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G037082P03AtanValue.hi = N3.frac (105403017199) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268607449169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930415806383 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930415806383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312758661611864211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687763570259807965650731663360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556486985518482863439 : Int) * (-930415806383 : Int) * (687763570259807965650731663360000 : Int) = (-517764287372824076737364053531137 : Int) * 312758661611864211250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.lo) - (1 : Rat))) = N3.frac (-517764287372824076737364053531137) (687763570259807965650731663360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (843224137591 : Int) * (2149261157061899892658536448 : Int) = (217009889519185494026796875 : Int) * 250206929289491369 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082P03AtanValue.lo) = N3.frac (217009889519185494026796875) (2149261157061899892658536448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687763570259807965650731663360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687763570259807965650731663360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-517764287372824076737364053531137 : Int) * 2149261157061899892658536448 + (217009889519185494026796875 : Int) * 687763570259807965650731663360000) * (687763570259807965650731663360000 : Int) = (-448321122726684718648789053531137 : Int) * 687763570259807965650731663360000 * 2149261157061899892658536448 := rfl
  have hBridge57 : ((q11EdgeS000G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P03AtanValue.lo)) = N3.frac (-448321122726684718648789053531137) (687763570259807965650731663360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((634303724587 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465207903189 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.hi) - (1 : Rat)) = N3.frac (-465207903189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312758661611864211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343881785129903982825365831680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556486985518482863439 : Int) * (-465207903189 : Int) * (343881785129903982825365831680000 : Int) = (-258882143685020820904885819606971 : Int) * 312758661611864211250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.hi) - (1 : Rat))) = N3.frac (-258882143685020820904885819606971) (343881785129903982825365831680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268657644632737486582317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (105403017199 : Int) * (268657644632737486582317056 : Int) = (27126236189930356416171875 : Int) * 250206929289491369 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082P03AtanValue.hi) = N3.frac (27126236189930356416171875) (268657644632737486582317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343881785129903982825365831680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268657644632737486582317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343881785129903982825365831680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-258882143685020820904885819606971 : Int) * 268657644632737486582317056 + (27126236189930356416171875 : Int) * 343881785129903982825365831680000) * (343881785129903982825365831680000 : Int) = (-224160561361909964692185819606971 : Int) * 343881785129903982825365831680000 * 268657644632737486582317056 := rfl
  have hBridge77 : ((q11EdgeS000G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P03AtanValue.hi)) = N3.frac (-224160561361909964692185819606971) (343881785129903982825365831680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687763570259807965650731663360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-716720554463 : Int) * 687763570259807965650731663360000 ≤ (-448321122726684718648789053531137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481039551621820865738618005618688 rfl
  have hInt80 : (-448321122726684718648789053531137 : Int) * 1099511627776 < ((-716720554463 : Int)+1) * 687763570259807965650731663360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206724018637987099912113657741311 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P03AtanValue.lo))) = N3.frac (-716720554463) 1099511627776 := root129_rdn_cert (-716720554463 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343881785129903982825365831680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-716720554457 : Int)-1) * 343881785129903982825365831680000 < (-224160561361909964692185819606971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96045403838790964852520862613503 rfl
  have hInt84 : (-224160561361909964692185819606971 : Int) * 1099511627776 ≤ (-716720554457 : Int) * 343881785129903982825365831680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247836381291113017972844969066496 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P03AtanValue.hi))) = N3.frac (-716720554457) 1099511627776 := root129_rup_cert (-716720554457 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082P03.g.lo = N3.frac (-716720554463) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-716720554463 : Int) * 1099511627776 = (-716720554463 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P03AtanValue.lo))) = q11EdgeS000G037082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082P03.g.hi = N3.frac (-716720554457) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-716720554457 : Int) * 1099511627776 = (-716720554457 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P03AtanValue.hi))) = q11EdgeS000G037082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082P03.l.lo = N3.frac (1268607449169) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268607449169 : Int) * 2199023255552 = (1268607449169 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.lo) = q11EdgeS000G037082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082P03.l.hi = N3.frac (634303724587) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (634303724587 : Int) * 1099511627776 = (634303724587 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P03LogValue.hi) = q11EdgeS000G037082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082P03.a.lo = N3.frac (843224137591) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (843224137591 : Int) * 549755813888 = (843224137591 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G037082P03AtanValue.lo = q11EdgeS000G037082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082P03.a.hi = N3.frac (105403017199) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (105403017199 : Int) * 68719476736 = (105403017199 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G037082P03AtanValue.hi = q11EdgeS000G037082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082P03_exact : edge (q11EdgeS000G037082X - pinnedEdge 3) q11EdgeS000G037082Y = q11EdgeS000G037082P03 := by
  rw [q11EdgeS000G037082P03U_exact]
  exact q11EdgeS000G037082P03AtU_exact

end Li2Lean.P0.Q11Data
end
