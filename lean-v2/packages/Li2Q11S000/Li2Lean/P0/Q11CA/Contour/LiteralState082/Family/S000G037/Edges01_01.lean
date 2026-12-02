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
def q11EdgeS000G037082P01U : Rat := ((1269353301842897832503 : Rat) / 625517323223728422500)
def q11EdgeS000G037082P01LogArgument : Rat := ((1612953364097938281667489290844255443245009 : Rat) / 391271921652978336892480342034338506250000)
def q11EdgeS000G037082P01AtanArgument : Rat := ((1269353301842897832503 : Rat) / 41177168412500000000)
theorem q11EdgeS000G037082P01U_exact : q11EdgeS000G037082X - pinnedEdge 1 = q11EdgeS000G037082P01U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 32 - (12 : Int) * 1251034646447456845000) * (625517323223728422500 : Int) = (1269353301842897832503 : Int) * 1251034646447456845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G037082X - pinnedEdge 1) = N3.frac (1269353301842897832503) (625517323223728422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082P01U = N3.frac (1269353301842897832503) (625517323223728422500) := rfl
  have hInt9 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269353301842897832503 : Int) * 625517323223728422500 = (1269353301842897832503 : Int) * 625517323223728422500 := rfl
  have hBridge12 : (q11EdgeS000G037082X - pinnedEdge 1) = q11EdgeS000G037082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082P01LogArgument_exact : q11EdgeS000G037082P01U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082P01LogArgument := by
  have hBridge1 : q11EdgeS000G037082P01U = N3.frac (1269353301842897832503) (625517323223728422500) := rfl
  have hInt2 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269353301842897832503 : Int) * (1269353301842897832503 : Int) * (391271921652978336892480342034338506250000 : Int) = (1611257804899466893897333040844255443245009 : Int) * 625517323223728422500 * 625517323223728422500 := rfl
  have hBridge6 : (q11EdgeS000G037082P01U * q11EdgeS000G037082P01U) = N3.frac (1611257804899466893897333040844255443245009) (391271921652978336892480342034338506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01U ^ 2) = (q11EdgeS000G037082P01U * q11EdgeS000G037082P01U) := pow_two q11EdgeS000G037082P01U
  have hBridge8 : (q11EdgeS000G037082P01U ^ 2) = N3.frac (1611257804899466893897333040844255443245009) (391271921652978336892480342034338506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611257804899466893897333040844255443245009 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 391271921652978336892480342034338506250000) * (391271921652978336892480342034338506250000 : Int) = (1612953364097938281667489290844255443245009 : Int) * 391271921652978336892480342034338506250000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082P01U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (1612953364097938281667489290844255443245009) (391271921652978336892480342034338506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082P01LogArgument = N3.frac (1612953364097938281667489290844255443245009) (391271921652978336892480342034338506250000) := rfl
  have hInt23 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612953364097938281667489290844255443245009 : Int) * 391271921652978336892480342034338506250000 = (1612953364097938281667489290844255443245009 : Int) * 391271921652978336892480342034338506250000 := rfl
  have hBridge26 : ((q11EdgeS000G037082P01U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082P01AtanArgument_exact : q11EdgeS000G037082P01U / q11EdgeS000G037082Y = q11EdgeS000G037082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G037082P01U = N3.frac (1269353301842897832503) (625517323223728422500) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269353301842897832503 : Int) * 250206929289491369 * (41177168412500000000 : Int) = (1269353301842897832503 : Int) * 625517323223728422500 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082P01U / q11EdgeS000G037082Y) = N3.frac (1269353301842897832503) (41177168412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082P01AtanArgument = N3.frac (1269353301842897832503) (41177168412500000000) := rfl
  have hInt10 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269353301842897832503 : Int) * 41177168412500000000 = (1269353301842897832503 : Int) * 41177168412500000000 := rfl
  have hBridge13 : (q11EdgeS000G037082P01U / q11EdgeS000G037082Y) = q11EdgeS000G037082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082P01LogK : Int := 2
def q11EdgeS000G037082P01LogDown : Rat := ((1133138413941 : Rat) / 1099511627776)
def q11EdgeS000G037082P01LogUp : Rat := ((566569206971 : Rat) / 549755813888)
def q11EdgeS000G037082P01LogY : Rat := ((33626786165 : Rat) / 2232650041717)
theorem q11EdgeS000G037082P01LogK_exact : logRed q11EdgeS000G037082P01LogArgument = q11EdgeS000G037082P01LogK := by
  have hBridge1 : q11EdgeS000G037082P01LogArgument = N3.frac (1612953364097938281667489290844255443245009) (391271921652978336892480342034338506250000) := rfl
  have hInt2 : (391271921652978336892480342034338506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-79777932399324345098559876045570729006111 : Int) * 1612953364097938281667489290844255443245009 + (328871246116130853221448777439847431864117 : Int) * 391271921652978336892480342034338506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082P01LogArgument.num = (1612953364097938281667489290844255443245009 : Int) ∧ q11EdgeS000G037082P01LogArgument.den = (391271921652978336892480342034338506250000 : Nat) := N3.canonical hInt2 (-79777932399324345098559876045570729006111) (328871246116130853221448777439847431864117) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1612953364097938281667489290844255443245009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1612953364097938281667489290844255443245009 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1612953364097938281667489290844255443245009 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391271921652978336892480342034338506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391271921652978336892480342034338506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391271921652978336892480342034338506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612953364097938281667489290844255443245009 : Int) * 1 * (1565087686611913347569921368137354025000000 : Int) = (1612953364097938281667489290844255443245009 : Int) * 391271921652978336892480342034338506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082P01LogArgument / pow2z (2 : Int)) = N3.frac (1612953364097938281667489290844255443245009) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1612953364097938281667489290844255443245009 : Int) * 3 ≤ (4 : Int) * 1565087686611913347569921368137354025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1421490654153838545277217600016649770264973 rfl
  have hBridge42 : (q11EdgeS000G037082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt45 : (2 : Int) * 1565087686611913347569921368137354025000000 ≤ (1612953364097938281667489290844255443245009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1708684719069988149862625136258058279735027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G037082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G037082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1612953364097938281667489290844255443245009 : Int) - (Nat.log2 391271921652978336892480342034338506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G037082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G037082P01LogDown_exact : rdn (q11EdgeS000G037082P01LogArgument / pow2z q11EdgeS000G037082P01LogK) = q11EdgeS000G037082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P01LogArgument = N3.frac (1612953364097938281667489290844255443245009) (391271921652978336892480342034338506250000) := rfl
  have hInt10 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612953364097938281667489290844255443245009 : Int) * 1 * (1565087686611913347569921368137354025000000 : Int) = (1612953364097938281667489290844255443245009 : Int) * 391271921652978336892480342034338506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P01LogArgument / pow2z q11EdgeS000G037082P01LogK) = N3.frac (1612953364097938281667489290844255443245009) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565087686611913347569921368137354025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133138413941 : Int) * 1565087686611913347569921368137354025000000 ≤ (1612953364097938281667489290844255443245009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86967301096964065969082376155766652769984 rfl
  have hInt18 : (1612953364097938281667489290844255443245009 : Int) * 1099511627776 < ((1133138413941 : Int)+1) * 1565087686611913347569921368137354025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1478120385514949281600838991981587372230015 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082P01LogArgument / pow2z q11EdgeS000G037082P01LogK)) = N3.frac (1133138413941) 1099511627776 := root129_rdn_cert (1133138413941 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P01LogDown = N3.frac (1133138413941) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133138413941 : Int) * 1099511627776 = (1133138413941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082P01LogArgument / pow2z q11EdgeS000G037082P01LogK)) = q11EdgeS000G037082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P01LogUp_exact : rup (q11EdgeS000G037082P01LogArgument / pow2z q11EdgeS000G037082P01LogK) = q11EdgeS000G037082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P01LogArgument = N3.frac (1612953364097938281667489290844255443245009) (391271921652978336892480342034338506250000) := rfl
  have hInt10 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612953364097938281667489290844255443245009 : Int) * 1 * (1565087686611913347569921368137354025000000 : Int) = (1612953364097938281667489290844255443245009 : Int) * 391271921652978336892480342034338506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P01LogArgument / pow2z q11EdgeS000G037082P01LogK) = N3.frac (1612953364097938281667489290844255443245009) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565087686611913347569921368137354025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133138413942 : Int)-1) * 1565087686611913347569921368137354025000000 < (1612953364097938281667489290844255443245009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86967301096964065969082376155766652769983 rfl
  have hInt18 : (1612953364097938281667489290844255443245009 : Int) * 1099511627776 ≤ (1133138413942 : Int) * 1565087686611913347569921368137354025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1478120385514949281600838991981587372230016 rfl
  have hBridge19 : (rup (q11EdgeS000G037082P01LogArgument / pow2z q11EdgeS000G037082P01LogK)) = N3.frac (1133138413942) 1099511627776 := root129_rup_cert (1133138413942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P01LogUp = N3.frac (566569206971) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133138413942 : Int) * 549755813888 = (566569206971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082P01LogArgument / pow2z q11EdgeS000G037082P01LogK)) = q11EdgeS000G037082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P01LogY_exact : logCoordinate q11EdgeS000G037082P01LogDown = q11EdgeS000G037082P01LogY := by
  have hBridge1 : q11EdgeS000G037082P01LogDown = N3.frac (1133138413941) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1133138413941 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (33626786165 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082P01LogDown - (1 : Rat)) = N3.frac (33626786165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1133138413941 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2232650041717 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082P01LogDown + (1 : Rat)) = N3.frac (2232650041717) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33626786165 : Int) * 1099511627776 * (2232650041717 : Int) = (33626786165 : Int) * 1099511627776 * (2232650041717 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082P01LogDown - (1 : Rat)) / (q11EdgeS000G037082P01LogDown + (1 : Rat))) = N3.frac (33626786165) (2232650041717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082P01LogDown = ((q11EdgeS000G037082P01LogDown - (1 : Rat)) / (q11EdgeS000G037082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082P01LogDown = N3.frac (33626786165) (2232650041717) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt23 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33626786165 : Int) * 2232650041717 = (33626786165 : Int) * 2232650041717 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082P01LogDown = q11EdgeS000G037082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082P01LogH0 : Rat := ((304701493670899681643565221840400802124090306738907271973931567677350505928591400667275005607881073300819894367350436654927876 : Rat) / 304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451)
def q11EdgeS000G037082P01LogH1 : Rat := ((20376908387073063732985105421020730764195188867156976119722332291597850554629316667528081795383283873 : Rat) / 61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859)
def q11EdgeS000G037082P01LogH2 : Rat := ((12263925360806745196427621368042061474788278737982226256853814275621648017056 : Rat) / 61309690905716670160763956161455282190912244152001816061240455247904215939655)
def q11EdgeS000G037082P01LogH3 : Rat := ((2460336135845934583569905597722192388805009316812479 : Rat) / 17219314295905826056727564766000461122424350110521253)
def q11EdgeS000G037082P01LogH4 : Rat := ((54842165143298219962054004 : Rat) / 493487894669113262190500811)
def q11EdgeS000G037082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P01LogP1 : Rat := ((1130760747786635407225 : Rat) / 4984726208778921840308089)
def q11EdgeS000G037082P01LogP2 : Rat := ((1278619868734990890999575658050041582200625 : Rat) / 24847495376487483487341363298701964101622438831921)
def q11EdgeS000G037082P01LogP3 : Rat := ((1445813158905627906073201352927798367942632438309446958524515625 : Rat) / 123857961425690242749018093255465216547297462933337002143920111611927708969)
def q11EdgeS000G037082P01LogP4 : Rat := ((1634868768723885336602371241756264716519971524278464713526105804721641908817750390625 : Rat) / 617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241)
def q11EdgeS000G037082P01LogP5 : Rat := ((1848645431455236479603391632642043982441434460686432380326114467970481137246910429276144193712699697265625 : Rat) / 3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449)
def q11EdgeS000G037082P01LogP6 : Rat := ((2090375690464670450525407158751356620626863185301510957837765287940067957516649609127787978669024262865760793434554140869140625 : Rat) / 15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961)
theorem q11EdgeS000G037082P01LogH6_exact : hsum (q11EdgeS000G037082P01LogY ^ 2) 6 0 = q11EdgeS000G037082P01LogH6 := by
  have hBridge1 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt2 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge6 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge8 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082P01LogH5_exact : hsum (q11EdgeS000G037082P01LogY ^ 2) 5 1 = q11EdgeS000G037082P01LogH5 := by
  have hBridge1 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt2 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge6 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge8 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1130760747786635407225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4984726208778921840308089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH6)) = q11EdgeS000G037082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 5 0 q11EdgeS000G037082P01LogH6 q11EdgeS000G037082P01LogH5 q11EdgeS000G037082P01LogH6_exact hBridge32
theorem q11EdgeS000G037082P01LogH4_exact : hsum (q11EdgeS000G037082P01LogY ^ 2) 4 2 = q11EdgeS000G037082P01LogH4 := by
  have hBridge1 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt2 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge6 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge8 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P01LogH4 = N3.frac (54842165143298219962054004) (493487894669113262190500811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54831988296568140243388979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1130760747786635407225 : Int) * (1 : Int) * (54831988296568140243388979 : Int) = (1130760747786635407225 : Int) * 4984726208778921840308089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH5) = N3.frac (1130760747786635407225) (54831988296568140243388979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54831988296568140243388979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493487894669113262190500811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54831988296568140243388979 + (1130760747786635407225 : Int) * 9) * (493487894669113262190500811 : Int) = (54842165143298219962054004 : Int) * 9 * 54831988296568140243388979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH5)) = N3.frac (54842165143298219962054004) (493487894669113262190500811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493487894669113262190500811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493487894669113262190500811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54842165143298219962054004 : Int) * 493487894669113262190500811 = (54842165143298219962054004 : Int) * 493487894669113262190500811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH5)) = q11EdgeS000G037082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 4 1 q11EdgeS000G037082P01LogH5 q11EdgeS000G037082P01LogH4 q11EdgeS000G037082P01LogH5_exact hBridge32
theorem q11EdgeS000G037082P01LogH3_exact : hsum (q11EdgeS000G037082P01LogY ^ 2) 3 3 = q11EdgeS000G037082P01LogH3 := by
  have hBridge1 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt2 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge6 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge8 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P01LogH3 = N3.frac (2460336135845934583569905597722192388805009316812479) (17219314295905826056727564766000461122424350110521253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P01LogH4 = N3.frac (54842165143298219962054004) (493487894669113262190500811) := rfl
  have hInt19 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493487894669113262190500811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2459902042272260865246794966571494446060621444360179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1130760747786635407225 : Int) * (54842165143298219962054004 : Int) * (2459902042272260865246794966571494446060621444360179 : Int) = (62013367667674046158661592956848963483981778900 : Int) * 4984726208778921840308089 * 493487894669113262190500811 := rfl
  have hBridge23 : ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH4) = N3.frac (62013367667674046158661592956848963483981778900) (2459902042272260865246794966571494446060621444360179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2459902042272260865246794966571494446060621444360179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17219314295905826056727564766000461122424350110521253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2459902042272260865246794966571494446060621444360179 + (62013367667674046158661592956848963483981778900 : Int) * 7) * (17219314295905826056727564766000461122424350110521253 : Int) = (2460336135845934583569905597722192388805009316812479 : Int) * 7 * 2459902042272260865246794966571494446060621444360179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH4)) = N3.frac (2460336135845934583569905597722192388805009316812479) (17219314295905826056727564766000461122424350110521253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17219314295905826056727564766000461122424350110521253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17219314295905826056727564766000461122424350110521253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2460336135845934583569905597722192388805009316812479 : Int) * 17219314295905826056727564766000461122424350110521253 = (2460336135845934583569905597722192388805009316812479 : Int) * 17219314295905826056727564766000461122424350110521253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH4)) = q11EdgeS000G037082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 3 2 q11EdgeS000G037082P01LogH4 q11EdgeS000G037082P01LogH3 q11EdgeS000G037082P01LogH4_exact hBridge32
theorem q11EdgeS000G037082P01LogH2_exact : hsum (q11EdgeS000G037082P01LogY ^ 2) 2 4 = q11EdgeS000G037082P01LogH2 := by
  have hBridge1 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt2 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge6 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge8 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P01LogH2 = N3.frac (12263925360806745196427621368042061474788278737982226256853814275621648017056) (61309690905716670160763956161455282190912244152001816061240455247904215939655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P01LogH3 = N3.frac (2460336135845934583569905597722192388805009316812479) (17219314295905826056727564766000461122424350110521253) := rfl
  have hInt19 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17219314295905826056727564766000461122424350110521253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12261938181143334032152791232291056438182448830400363212248091049580843187931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1130760747786635407225 : Int) * (2460336135845934583569905597722192388805009316812479 : Int) * (12261938181143334032152791232291056438182448830400363212248091049580843187931 : Int) = (397435932682232854966027150201007321165981516372608921144645208160965825 : Int) * 4984726208778921840308089 * 17219314295905826056727564766000461122424350110521253 := rfl
  have hBridge23 : ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH3) = N3.frac (397435932682232854966027150201007321165981516372608921144645208160965825) (12261938181143334032152791232291056438182448830400363212248091049580843187931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12261938181143334032152791232291056438182448830400363212248091049580843187931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61309690905716670160763956161455282190912244152001816061240455247904215939655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12261938181143334032152791232291056438182448830400363212248091049580843187931 + (397435932682232854966027150201007321165981516372608921144645208160965825 : Int) * 5) * (61309690905716670160763956161455282190912244152001816061240455247904215939655 : Int) = (12263925360806745196427621368042061474788278737982226256853814275621648017056 : Int) * 5 * 12261938181143334032152791232291056438182448830400363212248091049580843187931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH3)) = N3.frac (12263925360806745196427621368042061474788278737982226256853814275621648017056) (61309690905716670160763956161455282190912244152001816061240455247904215939655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61309690905716670160763956161455282190912244152001816061240455247904215939655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61309690905716670160763956161455282190912244152001816061240455247904215939655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12263925360806745196427621368042061474788278737982226256853814275621648017056 : Int) * 61309690905716670160763956161455282190912244152001816061240455247904215939655 = (12263925360806745196427621368042061474788278737982226256853814275621648017056 : Int) * 61309690905716670160763956161455282190912244152001816061240455247904215939655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH3)) = q11EdgeS000G037082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 2 3 q11EdgeS000G037082P01LogH3 q11EdgeS000G037082P01LogH2 q11EdgeS000G037082P01LogH3_exact hBridge32
theorem q11EdgeS000G037082P01LogH1_exact : hsum (q11EdgeS000G037082P01LogY ^ 2) 1 5 = q11EdgeS000G037082P01LogH1 := by
  have hBridge1 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt2 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge6 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge8 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P01LogH1 = N3.frac (20376908387073063732985105421020730764195188867156976119722332291597850554629316667528081795383283873) (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P01LogH2 = N3.frac (12263925360806745196427621368042061474788278737982226256853814275621648017056) (61309690905716670160763956161455282190912244152001816061240455247904215939655) := rfl
  have hInt19 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61309690905716670160763956161455282190912244152001816061240455247904215939655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1130760747786635407225 : Int) * (12263925360806745196427621368042061474788278737982226256853814275621648017056 : Int) * (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 : Int) = (2773513082357063528265275586335811582147878872350712230126498105294697248227092955750892061125920 : Int) * 4984726208778921840308089 * 61309690905716670160763956161455282190912244152001816061240455247904215939655 := rfl
  have hBridge23 : ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH2) = N3.frac (2773513082357063528265275586335811582147878872350712230126498105294697248227092955750892061125920) (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 + (2773513082357063528265275586335811582147878872350712230126498105294697248227092955750892061125920 : Int) * 3) * (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 : Int) = (20376908387073063732985105421020730764195188867156976119722332291597850554629316667528081795383283873 : Int) * 3 * 61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH2)) = N3.frac (20376908387073063732985105421020730764195188867156976119722332291597850554629316667528081795383283873) (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20376908387073063732985105421020730764195188867156976119722332291597850554629316667528081795383283873 : Int) * 61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 = (20376908387073063732985105421020730764195188867156976119722332291597850554629316667528081795383283873 : Int) * 61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH2)) = q11EdgeS000G037082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 1 4 q11EdgeS000G037082P01LogH2 q11EdgeS000G037082P01LogH1 q11EdgeS000G037082P01LogH2_exact hBridge32
theorem q11EdgeS000G037082P01LogH0_exact : hsum (q11EdgeS000G037082P01LogY ^ 2) 0 6 = q11EdgeS000G037082P01LogH0 := by
  have hBridge1 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt2 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge6 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge8 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P01LogH0 = N3.frac (304701493670899681643565221840400802124090306738907271973931567677350505928591400667275005607881073300819894367350436654927876) (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P01LogH1 = N3.frac (20376908387073063732985105421020730764195188867156976119722332291597850554629316667528081795383283873) (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859) := rfl
  have hInt19 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1130760747786635407225 : Int) * (20376908387073063732985105421020730764195188867156976119722332291597850554629316667528081795383283873 : Int) * (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 : Int) = (23041408165346500317340583761172268089131430237092273927300200232566784532874853040049129040109135780780971765395130182425 : Int) * 4984726208778921840308089 * 61122404621972120008370520436303184857839122964853876222476617380477667572143268723716992709966473859 := rfl
  have hBridge23 : ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH1) = N3.frac (23041408165346500317340583761172268089131430237092273927300200232566784532874853040049129040109135780780971765395130182425) (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 + (23041408165346500317340583761172268089131430237092273927300200232566784532874853040049129040109135780780971765395130182425 : Int) * 1) * (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 : Int) = (304701493670899681643565221840400802124090306738907271973931567677350505928591400667275005607881073300819894367350436654927876 : Int) * 1 * 304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH1)) = N3.frac (304701493670899681643565221840400802124090306738907271973931567677350505928591400667275005607881073300819894367350436654927876) (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304701493670899681643565221840400802124090306738907271973931567677350505928591400667275005607881073300819894367350436654927876 : Int) * 304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 = (304701493670899681643565221840400802124090306738907271973931567677350505928591400667275005607881073300819894367350436654927876 : Int) * 304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P01LogY ^ 2) * q11EdgeS000G037082P01LogH1)) = q11EdgeS000G037082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 0 5 q11EdgeS000G037082P01LogH1 q11EdgeS000G037082P01LogH0 q11EdgeS000G037082P01LogH1_exact hBridge32
theorem q11EdgeS000G037082P01LogP0_exact : (q11EdgeS000G037082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P01LogP0 := by
  have hBridge1 : q11EdgeS000G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082P01LogP1_exact : (q11EdgeS000G037082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P01LogP1 := by
  have hBridge1 : q11EdgeS000G037082P01LogP1 = N3.frac (1130760747786635407225) (4984726208778921840308089) := rfl
  have hBridge2 : q11EdgeS000G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt4 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge8 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge10 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1130760747786635407225 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 1 * 4984726208778921840308089 := rfl
  have hBridge15 : (q11EdgeS000G037082P01LogP0 * (q11EdgeS000G037082P01LogY ^ 2)) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1130760747786635407225 : Int) * 4984726208778921840308089 = (1130760747786635407225 : Int) * 4984726208778921840308089 := rfl
  have hBridge19 : (q11EdgeS000G037082P01LogP0 * (q11EdgeS000G037082P01LogY ^ 2)) = q11EdgeS000G037082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 0 q11EdgeS000G037082P01LogP0 q11EdgeS000G037082P01LogP1 q11EdgeS000G037082P01LogP0_exact hBridge19
theorem q11EdgeS000G037082P01LogP2_exact : (q11EdgeS000G037082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P01LogP2 := by
  have hBridge1 : q11EdgeS000G037082P01LogP2 = N3.frac (1278619868734990890999575658050041582200625) (24847495376487483487341363298701964101622438831921) := rfl
  have hBridge2 : q11EdgeS000G037082P01LogP1 = N3.frac (1130760747786635407225) (4984726208778921840308089) := rfl
  have hBridge3 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt4 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge8 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge10 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge9.trans hBridge8
  have hInt11 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24847495376487483487341363298701964101622438831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1130760747786635407225 : Int) * (1130760747786635407225 : Int) * (24847495376487483487341363298701964101622438831921 : Int) = (1278619868734990890999575658050041582200625 : Int) * 4984726208778921840308089 * 4984726208778921840308089 := rfl
  have hBridge15 : (q11EdgeS000G037082P01LogP1 * (q11EdgeS000G037082P01LogY ^ 2)) = N3.frac (1278619868734990890999575658050041582200625) (24847495376487483487341363298701964101622438831921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24847495376487483487341363298701964101622438831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24847495376487483487341363298701964101622438831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1278619868734990890999575658050041582200625 : Int) * 24847495376487483487341363298701964101622438831921 = (1278619868734990890999575658050041582200625 : Int) * 24847495376487483487341363298701964101622438831921 := rfl
  have hBridge19 : (q11EdgeS000G037082P01LogP1 * (q11EdgeS000G037082P01LogY ^ 2)) = q11EdgeS000G037082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 1 q11EdgeS000G037082P01LogP1 q11EdgeS000G037082P01LogP2 q11EdgeS000G037082P01LogP1_exact hBridge19
theorem q11EdgeS000G037082P01LogP3_exact : (q11EdgeS000G037082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P01LogP3 := by
  have hBridge1 : q11EdgeS000G037082P01LogP3 = N3.frac (1445813158905627906073201352927798367942632438309446958524515625) (123857961425690242749018093255465216547297462933337002143920111611927708969) := rfl
  have hBridge2 : q11EdgeS000G037082P01LogP2 = N3.frac (1278619868734990890999575658050041582200625) (24847495376487483487341363298701964101622438831921) := rfl
  have hBridge3 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt4 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge8 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge10 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge9.trans hBridge8
  have hInt11 : (24847495376487483487341363298701964101622438831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123857961425690242749018093255465216547297462933337002143920111611927708969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1278619868734990890999575658050041582200625 : Int) * (1130760747786635407225 : Int) * (123857961425690242749018093255465216547297462933337002143920111611927708969 : Int) = (1445813158905627906073201352927798367942632438309446958524515625 : Int) * 24847495376487483487341363298701964101622438831921 * 4984726208778921840308089 := rfl
  have hBridge15 : (q11EdgeS000G037082P01LogP2 * (q11EdgeS000G037082P01LogY ^ 2)) = N3.frac (1445813158905627906073201352927798367942632438309446958524515625) (123857961425690242749018093255465216547297462933337002143920111611927708969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123857961425690242749018093255465216547297462933337002143920111611927708969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123857961425690242749018093255465216547297462933337002143920111611927708969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1445813158905627906073201352927798367942632438309446958524515625 : Int) * 123857961425690242749018093255465216547297462933337002143920111611927708969 = (1445813158905627906073201352927798367942632438309446958524515625 : Int) * 123857961425690242749018093255465216547297462933337002143920111611927708969 := rfl
  have hBridge19 : (q11EdgeS000G037082P01LogP2 * (q11EdgeS000G037082P01LogY ^ 2)) = q11EdgeS000G037082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 2 q11EdgeS000G037082P01LogP2 q11EdgeS000G037082P01LogP3 q11EdgeS000G037082P01LogP2_exact hBridge19
theorem q11EdgeS000G037082P01LogP4_exact : (q11EdgeS000G037082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P01LogP4 := by
  have hBridge1 : q11EdgeS000G037082P01LogP4 = N3.frac (1634868768723885336602371241756264716519971524278464713526105804721641908817750390625) (617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241) := rfl
  have hBridge2 : q11EdgeS000G037082P01LogP3 = N3.frac (1445813158905627906073201352927798367942632438309446958524515625) (123857961425690242749018093255465216547297462933337002143920111611927708969) := rfl
  have hBridge3 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt4 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge8 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge10 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge9.trans hBridge8
  have hInt11 : (123857961425690242749018093255465216547297462933337002143920111611927708969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1445813158905627906073201352927798367942632438309446958524515625 : Int) * (1130760747786635407225 : Int) * (617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241 : Int) = (1634868768723885336602371241756264716519971524278464713526105804721641908817750390625 : Int) * 123857961425690242749018093255465216547297462933337002143920111611927708969 * 4984726208778921840308089 := rfl
  have hBridge15 : (q11EdgeS000G037082P01LogP3 * (q11EdgeS000G037082P01LogY ^ 2)) = N3.frac (1634868768723885336602371241756264716519971524278464713526105804721641908817750390625) (617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1634868768723885336602371241756264716519971524278464713526105804721641908817750390625 : Int) * 617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241 = (1634868768723885336602371241756264716519971524278464713526105804721641908817750390625 : Int) * 617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241 := rfl
  have hBridge19 : (q11EdgeS000G037082P01LogP3 * (q11EdgeS000G037082P01LogY ^ 2)) = q11EdgeS000G037082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 3 q11EdgeS000G037082P01LogP3 q11EdgeS000G037082P01LogP4 q11EdgeS000G037082P01LogP3_exact hBridge19
theorem q11EdgeS000G037082P01LogP5_exact : (q11EdgeS000G037082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P01LogP5 := by
  have hBridge1 : q11EdgeS000G037082P01LogP5 = N3.frac (1848645431455236479603391632642043982441434460686432380326114467970481137246910429276144193712699697265625) (3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449) := rfl
  have hBridge2 : q11EdgeS000G037082P01LogP4 = N3.frac (1634868768723885336602371241756264716519971524278464713526105804721641908817750390625) (617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241) := rfl
  have hBridge3 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt4 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge8 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge10 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge9.trans hBridge8
  have hInt11 : (617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1634868768723885336602371241756264716519971524278464713526105804721641908817750390625 : Int) * (1130760747786635407225 : Int) * (3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449 : Int) = (1848645431455236479603391632642043982441434460686432380326114467970481137246910429276144193712699697265625 : Int) * 617398026484566868771419398346496816745849726917715921439157751317956238102457259835525178888550241 * 4984726208778921840308089 := rfl
  have hBridge15 : (q11EdgeS000G037082P01LogP4 * (q11EdgeS000G037082P01LogY ^ 2)) = N3.frac (1848645431455236479603391632642043982441434460686432380326114467970481137246910429276144193712699697265625) (3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848645431455236479603391632642043982441434460686432380326114467970481137246910429276144193712699697265625 : Int) * 3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449 = (1848645431455236479603391632642043982441434460686432380326114467970481137246910429276144193712699697265625 : Int) * 3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449 := rfl
  have hBridge19 : (q11EdgeS000G037082P01LogP4 * (q11EdgeS000G037082P01LogY ^ 2)) = q11EdgeS000G037082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 4 q11EdgeS000G037082P01LogP4 q11EdgeS000G037082P01LogP5 q11EdgeS000G037082P01LogP4_exact hBridge19
theorem q11EdgeS000G037082P01LogP6_exact : (q11EdgeS000G037082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P01LogP6 := by
  have hBridge1 : q11EdgeS000G037082P01LogP6 = N3.frac (2090375690464670450525407158751356620626863185301510957837765287940067957516649609127787978669024262865760793434554140869140625) (15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961) := rfl
  have hBridge2 : q11EdgeS000G037082P01LogP5 = N3.frac (1848645431455236479603391632642043982441434460686432380326114467970481137246910429276144193712699697265625) (3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449) := rfl
  have hBridge3 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hInt4 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge8 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge10 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge9.trans hBridge8
  have hInt11 : (3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1848645431455236479603391632642043982441434460686432380326114467970481137246910429276144193712699697265625 : Int) * (1130760747786635407225 : Int) * (15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961 : Int) = (2090375690464670450525407158751356620626863185301510957837765287940067957516649609127787978669024262865760793434554140869140625 : Int) * 3077560123866003385285332133905450806626274498067375552525295631081999385293520462770050065442838021869081953490757995199449 * 4984726208778921840308089 := rfl
  have hBridge15 : (q11EdgeS000G037082P01LogP5 * (q11EdgeS000G037082P01LogY ^ 2)) = N3.frac (2090375690464670450525407158751356620626863185301510957837765287940067957516649609127787978669024262865760793434554140869140625) (15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2090375690464670450525407158751356620626863185301510957837765287940067957516649609127787978669024262865760793434554140869140625 : Int) * 15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961 = (2090375690464670450525407158751356620626863185301510957837765287940067957516649609127787978669024262865760793434554140869140625 : Int) * 15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961 := rfl
  have hBridge19 : (q11EdgeS000G037082P01LogP5 * (q11EdgeS000G037082P01LogY ^ 2)) = q11EdgeS000G037082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01LogY ^ 2) 5 q11EdgeS000G037082P01LogP5 q11EdgeS000G037082P01LogP6 q11EdgeS000G037082P01LogP5_exact hBridge19
def q11EdgeS000G037082P01LogPositive : QI := ⟨((1557369594735 : Rat) / 1099511627776), ((1557369594737 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P01LogPositive_exact : logPos q11EdgeS000G037082P01LogArgument q11EdgeS000G037082P01LogK = q11EdgeS000G037082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082P01LogArgument q11EdgeS000G037082P01LogK q11EdgeS000G037082P01LogDown q11EdgeS000G037082P01LogUp q11EdgeS000G037082P01LogY q11EdgeS000G037082P01LogH0 q11EdgeS000G037082P01LogP6 q11EdgeS000G037082P01LogPositive
    q11EdgeS000G037082P01LogDown_exact q11EdgeS000G037082P01LogUp_exact q11EdgeS000G037082P01LogY_exact q11EdgeS000G037082P01LogH0_exact q11EdgeS000G037082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P01LogDown = N3.frac (1133138413941) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082P01LogUp = N3.frac (566569206971) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G037082P01LogY = N3.frac (33626786165) (2232650041717) := rfl
  have hBridge7 : q11EdgeS000G037082P01LogH0 = N3.frac (304701493670899681643565221840400802124090306738907271973931567677350505928591400667275005607881073300819894367350436654927876) (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451) := rfl
  have hBridge8 : q11EdgeS000G037082P01LogP6 = N3.frac (2090375690464670450525407158751356620626863185301510957837765287940067957516649609127787978669024262865760793434554140869140625) (15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1133138413941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133138413940 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2232650041717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2232650041716 rfl
  have hInt15 : (0 : Int) * 2232650041717 ≤ (33626786165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33626786165 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G037082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33626786165 : Int) * (304701493670899681643565221840400802124090306738907271973931567677350505928591400667275005607881073300819894367350436654927876 : Int) * (680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 : Int) = (10246131971827444477794743463057945530921262539858493320430894280629491176615307789896294926825392690637361307068781091014637579749635540 : Int) * 2232650041717 * 304678452262734335143247881256639629856001175308670179700004267477117939144058525814234956478840964165039113395585041524745451 := rfl
  have hBridge21 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0) = N3.frac (10246131971827444477794743463057945530921262539858493320430894280629491176615307789896294926825392690637361307068781091014637579749635540) (680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10246131971827444477794743463057945530921262539858493320430894280629491176615307789896294926825392690637361307068781091014637579749635540 : Int) * (680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 : Int) = (20492263943654888955589486926115891061842525079716986640861788561258982353230615579792589853650785381274722614137562182029275159499271080 : Int) * 1 * 680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) = N3.frac (20492263943654888955589486926115891061842525079716986640861788561258982353230615579792589853650785381274722614137562182029275159499271080) (680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34250625722701459175072573649334454196297935824751710077283671234135667580760419450297373379133422955619699286814363025422750387657119861139277183391811313204037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33626786165 : Int) * (2090375690464670450525407158751356620626863185301510957837765287940067957516649609127787978669024262865760793434554140869140625 : Int) * (34250625722701459175072573649334454196297935824751710077283671234135667580760419450297373379133422955619699286814363025422750387657119861139277183391811313204037 : Int) = (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125 : Int) * 2232650041717 * 15340794608527772150189014337177498977566663372048110624393720608381441319020819181110276846239224133230907719893662542099670848043872122049163042961 := rfl
  have hBridge31 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) = N3.frac (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125) (34250625722701459175072573649334454196297935824751710077283671234135667580760419450297373379133422955619699286814363025422750387657119861139277183391811313204037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2232650041717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (33626786165 : Int) * (33626786165 : Int) * (4984726208778921840308089 : Int) = (1130760747786635407225 : Int) * 2232650041717 * 2232650041717 := rfl
  have hBridge36 : (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) = N3.frac (1130760747786635407225) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G037082P01LogY ^ 2) = (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogY) := pow_two q11EdgeS000G037082P01LogY
  have hBridge38 : (q11EdgeS000G037082P01LogY ^ 2) = N3.frac (1130760747786635407225) (4984726208778921840308089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4984726208778921840308089 - (1130760747786635407225 : Int) * 1) * (4984726208778921840308089 : Int) = (4983595448031135204900864 : Int) * 1 * 4984726208778921840308089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2)) = N3.frac (4983595448031135204900864) (4984726208778921840308089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34250625722701459175072573649334454196297935824751710077283671234135667580760419450297373379133422955619699286814363025422750387657119861139277183391811313204037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4984726208778921840308089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34242856135861132122376045220245653886588922104844302073121131683614138426002751249898627381267062688723761618382313463966161161876295825255930517201855669338112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4983595448031135204900864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125 : Int) * 4984726208778921840308089 * (34242856135861132122376045220245653886588922104844302073121131683614138426002751249898627381267062688723761618382313463966161161876295825255930517201855669338112 : Int) = (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125 : Int) * 34250625722701459175072573649334454196297935824751710077283671234135667580760419450297373379133422955619699286814363025422750387657119861139277183391811313204037 * (4983595448031135204900864 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))) = N3.frac (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125) (34242856135861132122376045220245653886588922104844302073121131683614138426002751249898627381267062688723761618382313463966161161876295825255930517201855669338112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34242856135861132122376045220245653886588922104844302073121131683614138426002751249898627381267062688723761618382313463966161161876295825255930517201855669338112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17121428067930566061188022610122826943294461052422151036560565841807069213001375624949313690633531344361880809191156731983080580938147912627965258600927834669056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125 : Int) * (17121428067930566061188022610122826943294461052422151036560565841807069213001375624949313690633531344361880809191156731983080580938147912627965258600927834669056 : Int) = (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125 : Int) * 1 * 34242856135861132122376045220245653886588922104844302073121131683614138426002751249898627381267062688723761618382313463966161161876295825255930517201855669338112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2)))) = N3.frac (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125) (17121428067930566061188022610122826943294461052422151036560565841807069213001375624949313690633531344361880809191156731983080580938147912627965258600927834669056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G037082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G037082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G037082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G037082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((566569206971 : Int) * 1099511627776 - (1133138413941 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G037082P01LogUp - q11EdgeS000G037082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133138413941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1133138413941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1133138413941 : Int) = (1 : Int) * 1099511627776 * (1133138413941 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G037082P01LogUp - q11EdgeS000G037082P01LogDown) / q11EdgeS000G037082P01LogDown) = N3.frac (1) (1133138413941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17121428067930566061188022610122826943294461052422151036560565841807069213001375624949313690633531344361880809191156731983080580938147912627965258600927834669056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20492263943654888955589486926115891061842525079716986640861788561258982353230615579792589853650785381274722614137562182029275159499271080 : Int) * 17121428067930566061188022610122826943294461052422151036560565841807069213001375624949313690633531344361880809191156731983080580938147912627965258600927834669056 - (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125 : Int) * 680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367) * (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 : Int) = (17020858884908510653129267600362692019151744139105932806683550844594534722319890226241812118249449311566110603502914479368396252166509596432236164693917025082395 : Int) * 680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 * 17121428067930566061188022610122826943294461052422151036560565841807069213001375624949313690633531344361880809191156731983080580938147912627965258600927834669056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))))) = N3.frac (17020858884908510653129267600362692019151744139105932806683550844594534722319890226241812118249449311566110603502914479368396252166509596432236164693917025082395) (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G037082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17020858884908510653129267600362692019151744139105932806683550844594534722319890226241812118249449311566110603502914479368396252166509596432236164693917025082395 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848) * (269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 : Int) = (381606603615924563779470726575607807555368680971722805827089789558225707218001741278505583417227506804810486785760972278813794546163582615854493368494208401738275782376640888791 : Int) * 565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))))) + ((q11EdgeS000G037082P01LogK : Rat) * L2.lo)) = N3.frac (381606603615924563779470726575607807555368680971722805827089789558225707218001741278505583417227506804810486785760972278813794546163582615854493368494208401738275782376640888791) (269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17121428067930566061188022610122826943294461052422151036560565841807069213001375624949313690633531344361880809191156731983080580938147912627965258600927834669056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20492263943654888955589486926115891061842525079716986640861788561258982353230615579792589853650785381274722614137562182029275159499271080 : Int) * 17121428067930566061188022610122826943294461052422151036560565841807069213001375624949313690633531344361880809191156731983080580938147912627965258600927834669056 + (70292616347769702727012078426892077485476556586844680030614864099020318542980680833370958518160860196583688300864488017121879044189453125 : Int) * 680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367) * (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 : Int) = (17020858884908510653133906913041644819531726936282107683797592297329266471201910807272347459273286036501113086765113096141370775594366652641366208710833528988645 : Int) * 680240359154664806402060641258508331981236462755703507059008414327865393172911334931841196974923958070883078595589636483844108462955979367 * 17121428067930566061188022610122826943294461052422151036560565841807069213001375624949313690633531344361880809191156731983080580938147912627965258600927834669056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))))) = N3.frac (17020858884908510653133906913041644819531726936282107683797592297329266471201910807272347459273286036501113086765113096141370775594366652641366208710833528988645) (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133138413941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17020858884908510653133906913041644819531726936282107683797592297329266471201910807272347459273286036501113086765113096141370775594366652641366208710833528988645 : Int) * 1133138413941 + (1 : Int) * 565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848) * (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 : Int) = (17020858885407132109515957822795504553925596857153006285300050938445587969949985420207658112139839266166869678893338047165644712410945021189321026224461822387173 : Int) * 565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 * 1133138413941 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))))) + ((q11EdgeS000G037082P01LogUp - q11EdgeS000G037082P01LogDown) / q11EdgeS000G037082P01LogDown)) = N3.frac (17020858885407132109515957822795504553925596857153006285300050938445587969949985420207658112139839266166869678893338047165644712410945021189321026224461822387173) (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G037082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17020858885407132109515957822795504553925596857153006285300050938445587969949985420207658112139839266166869678893338047165644712410945021189321026224461822387173 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848) * (269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 : Int) = (381606603616162325018292092158510825502952958225024035331138105809651886730046215183842493932988157795223873025276389681331653334487486543213105514810957287626482124629210677289 : Int) * 565007126241708680019204746134053289128717214729930984206498672779633284029045395623327351790906534363942066703308172155441659170958881116722853533830618544078848 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))))) + ((q11EdgeS000G037082P01LogUp - q11EdgeS000G037082P01LogDown) / q11EdgeS000G037082P01LogDown)) + ((q11EdgeS000G037082P01LogK : Rat) * L2.hi)) = N3.frac (381606603616162325018292092158510825502952958225024035331138105809651886730046215183842493932988157795223873025276389681331653334487486543213105514810957287626482124629210677289) (269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557369594735 : Int) * 269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 ≤ (381606603615924563779470726575607807555368680971722805827089789558225707218001741278505583417227506804810486785760972278813794546163582615854493368494208401738275782376640888791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59113046079118375133419100920296993441563323945797497607482772838670639734019544563713847269721945911063505604190012285023502229711467430650153580730008764540357553591802658816 rfl
  have hInt114 : (381606603615924563779470726575607807555368680971722805827089789558225707218001741278505583417227506804810486785760972278813794546163582615854493368494208401738275782376640888791 : Int) * 1099511627776 < ((1557369594735 : Int)+1) * 269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210303346362492285428716951275277428025606063265969214679704170587286698612960262156699051647908504511195856951937618022861505233247288595008860898826369859459642446408197341183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))))) + ((q11EdgeS000G037082P01LogK : Rat) * L2.lo))) = N3.frac (1557369594735) 1099511627776 := root129_rdn_cert (1557369594735 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557369594737 : Int)-1) * 269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 < (381606603616162325018292092158510825502952958225024035331138105809651886730046215183842493932988157795223873025276389681331653334487486543213105514810957287626482124629210677289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51117900356025670316163387816053901696119058392352168677928946201514202749581952722146021630940370838600144738551099237261124667859612493964789516349861071630332224067824779263 rfl
  have hInt118 : (381606603616162325018292092158510825502952958225024035331138105809651886730046215183842493932988157795223873025276389681331653334487486543213105514810957287626482124629210677289 : Int) * 1099511627776 ≤ (1557369594737 : Int) * 269416392441610660562136052195574421467169387211766712287186943425957338346979806720412898917630450422259362556127630307885007462958756025659014479556378624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218298492085584990245972664379520519771050328819414543609257997224443135597397853998266877286690079583659217817576531070623882795099143531694224963206517552369667775932175220736 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))))) + ((q11EdgeS000G037082P01LogUp - q11EdgeS000G037082P01LogDown) / q11EdgeS000G037082P01LogDown)) + ((q11EdgeS000G037082P01LogK : Rat) * L2.hi))) = N3.frac (1557369594737) 1099511627776 := root129_rup_cert (1557369594737 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G037082P01LogPositive.lo = N3.frac (1557369594735) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G037082P01LogPositive.hi = N3.frac (1557369594737) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557369594735 : Int) * 1099511627776 = (1557369594735 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))))) + ((q11EdgeS000G037082P01LogK : Rat) * L2.lo))) = q11EdgeS000G037082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557369594737 : Int) * 1099511627776 = (1557369594737 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P01LogY * q11EdgeS000G037082P01LogP6) / ((1 : Rat) - (q11EdgeS000G037082P01LogY ^ 2))))) + ((q11EdgeS000G037082P01LogUp - q11EdgeS000G037082P01LogDown) / q11EdgeS000G037082P01LogDown)) + ((q11EdgeS000G037082P01LogK : Rat) * L2.hi))) = q11EdgeS000G037082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G037082P01LogValue : QI := ⟨((1557369594735 : Rat) / 1099511627776), ((1557369594737 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P01LogValue_exact : logI q11EdgeS000G037082P01LogArgument = q11EdgeS000G037082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082P01LogArgument q11EdgeS000G037082P01LogK q11EdgeS000G037082P01LogPositive q11EdgeS000G037082P01LogValue q11EdgeS000G037082P01LogK_exact q11EdgeS000G037082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P01LogArgument = N3.frac (1612953364097938281667489290844255443245009) (391271921652978336892480342034338506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391271921652978336892480342034338506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391271921652978336892480342034338506249999 rfl
  have hInt7 : (0 : Int) * 391271921652978336892480342034338506250000 < (1612953364097938281667489290844255443245009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612953364097938281667489290844255443245008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P01LogPositive.lo = N3.frac (1557369594735) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082P01LogPositive.hi = N3.frac (1557369594737) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082P01LogValue.lo = N3.frac (1557369594735) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082P01LogValue.hi = N3.frac (1557369594737) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1557369594735 : Int) * 1099511627776 = (1557369594735 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082P01LogPositive.lo = q11EdgeS000G037082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1557369594737 : Int) * 1099511627776 = (1557369594737 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082P01LogPositive.hi = q11EdgeS000G037082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082P01AtanMagnitude : Rat := ((1269353301842897832503 : Rat) / 41177168412500000000)
def q11EdgeS000G037082P01AtanReduced : Rat := ((41177168412500000000 : Rat) / 1269353301842897832503)
def q11EdgeS000G037082P01AtanRatio : Rat := ((41177168412500000000 : Rat) / 1269353301842897832503)
def q11EdgeS000G037082P01AtanDown : Rat := ((17833795919 : Rat) / 549755813888)
def q11EdgeS000G037082P01AtanUp : Rat := ((35667591839 : Rat) / 1099511627776)
def q11EdgeS000G037082P01AtanIndex : Nat := 0
theorem q11EdgeS000G037082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082P01AtanArgument = q11EdgeS000G037082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082P01AtanArgument = N3.frac (1269353301842897832503) (41177168412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41177168412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41177168412499999999 rfl
  have hInt5 : (0 : Int) * 41177168412500000000 ≤ (1269353301842897832503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269353301842897832503 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082P01AtanMagnitude = N3.frac (1269353301842897832503) (41177168412500000000) := rfl
  have hInt8 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269353301842897832503 : Int) * 41177168412500000000 = (1269353301842897832503 : Int) * 41177168412500000000 := rfl
  have hBridge11 : q11EdgeS000G037082P01AtanArgument = q11EdgeS000G037082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082P01AtanMagnitude = q11EdgeS000G037082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G037082P01AtanMagnitude = N3.frac (1269353301842897832503) (41177168412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41177168412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41177168412499999999 rfl
  have hInt5 : (1 : Int) * 41177168412500000000 < (1269353301842897832503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228176133430397832502 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 41177168412500000000 * (1269353301842897832503 : Int) = (41177168412500000000 : Int) * 1 * (1269353301842897832503 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082P01AtanMagnitude) = N3.frac (41177168412500000000) (1269353301842897832503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082P01AtanReduced = N3.frac (41177168412500000000) (1269353301842897832503) := rfl
  have hInt14 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (41177168412500000000 : Int) * 1269353301842897832503 = (41177168412500000000 : Int) * 1269353301842897832503 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082P01AtanMagnitude) = q11EdgeS000G037082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082P01AtanIndex_exact : atIdx q11EdgeS000G037082P01AtanReduced = q11EdgeS000G037082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G037082P01AtanReduced = N3.frac (41177168412500000000) (1269353301842897832503) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269353301842897832503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269353301842897832502 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (41177168412500000000 : Int) * 8 < (1 : Int) * 1269353301842897832503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939935954542897832502 rfl
  have hBridge13 : q11EdgeS000G037082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082P01AtanIndex]
theorem q11EdgeS000G037082P01AtanRatio_exact : (q11EdgeS000G037082P01AtanReduced - (q11EdgeS000G037082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082P01AtanReduced * ((q11EdgeS000G037082P01AtanIndex : Rat) / 4)) = q11EdgeS000G037082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G037082P01AtanReduced = N3.frac (41177168412500000000) (1269353301842897832503) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((41177168412500000000 : Int) * 1 - (0 : Int) * 1269353301842897832503) * (1269353301842897832503 : Int) = (41177168412500000000 : Int) * 1269353301842897832503 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082P01AtanReduced - ((q11EdgeS000G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (41177168412500000000) (1269353301842897832503) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41177168412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269353301842897832503 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082P01AtanReduced * ((q11EdgeS000G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082P01AtanReduced * ((q11EdgeS000G037082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (41177168412500000000 : Int) * 1 * (1269353301842897832503 : Int) = (41177168412500000000 : Int) * 1269353301842897832503 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P01AtanReduced - ((q11EdgeS000G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P01AtanReduced * ((q11EdgeS000G037082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (41177168412500000000) (1269353301842897832503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082P01AtanRatio = N3.frac (41177168412500000000) (1269353301842897832503) := rfl
  have hInt35 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269353301842897832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (41177168412500000000 : Int) * 1269353301842897832503 = (41177168412500000000 : Int) * 1269353301842897832503 := rfl
  have hBridge38 : ((q11EdgeS000G037082P01AtanReduced - ((q11EdgeS000G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P01AtanReduced * ((q11EdgeS000G037082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082P01AtanDown_exact : rdn q11EdgeS000G037082P01AtanRatio = q11EdgeS000G037082P01AtanDown := by
  have hBridge1 : q11EdgeS000G037082P01AtanRatio = N3.frac (41177168412500000000) (1269353301842897832503) := rfl
  have hInt2 : 0 < (1269353301842897832503 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35667591838 : Int) * 1269353301842897832503 ≤ (41177168412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84271736748106089486 rfl
  have hInt4 : (41177168412500000000 : Int) * 1099511627776 < ((35667591838 : Int)+1) * 1269353301842897832503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185081565094791743016 rfl
  have hBridge5 : (rdn q11EdgeS000G037082P01AtanRatio) = N3.frac (35667591838) 1099511627776 := root129_rdn_cert (35667591838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35667591838 : Int) * 549755813888 = (17833795919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082P01AtanRatio) = q11EdgeS000G037082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082P01AtanUp_exact : rup q11EdgeS000G037082P01AtanRatio = q11EdgeS000G037082P01AtanUp := by
  have hBridge1 : q11EdgeS000G037082P01AtanRatio = N3.frac (41177168412500000000) (1269353301842897832503) := rfl
  have hInt2 : 0 < (1269353301842897832503 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35667591839 : Int)-1) * 1269353301842897832503 < (41177168412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84271736748106089485 rfl
  have hInt4 : (41177168412500000000 : Int) * 1099511627776 ≤ (35667591839 : Int) * 1269353301842897832503 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185081565094791743017 rfl
  have hBridge5 : (rup q11EdgeS000G037082P01AtanRatio) = N3.frac (35667591839) 1099511627776 := root129_rup_cert (35667591839 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P01AtanUp = N3.frac (35667591839) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35667591839 : Int) * 1099511627776 = (35667591839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082P01AtanRatio) = q11EdgeS000G037082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082P01AtanH0 : Rat := ((8734725843833171861936976889406939538668365553197630651213188915285060342743994295824159981022067326971398778292128038437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G037082P01AtanH1 : Rat := ((9630892620709991439743170696169122485055620950681559935921638416149172346092489879465977734195643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G037082P01AtanH2 : Rat := ((19117272195361104512570104023303517094043521423964193342622162800587055717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G037082P01AtanH3 : Rat := ((9035646283762716523353629942742900161738329857919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G037082P01AtanH4 : Rat := ((3321683605448305360950935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G037082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P01AtanP1 : Rat := ((318044276880541054561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G037082P01AtanP2 : Rat := ((101152162056466261147612034439397978902721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G037082P01AtanP3 : Rat := ((32170866236152114593445170642200518968141321663969978972360481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G037082P01AtanP4 : Rat := ((10231759888697612793463555489517447437462616296129090188072053752824049011181203841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G037082P01AtanP5 : Rat := ((3254152675016157486234189992049046398076086824560397342811693108044451658114407628606710626415643768801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G037082P01AtanP6 : Rat := ((1034964634384392124172559353110393214379016347626786685181478810358777885621353474910143696001046103627621300763741010551361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G037082P01AtanH6_exact : hsum (-q11EdgeS000G037082P01AtanDown ^ 2) 6 0 = q11EdgeS000G037082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge8 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (-318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082P01AtanH5_exact : hsum (-q11EdgeS000G037082P01AtanDown ^ 2) 5 1 = q11EdgeS000G037082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge8 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (-318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-318044276880541054561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH6)) = q11EdgeS000G037082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P01AtanDown ^ 2) 5 0 q11EdgeS000G037082P01AtanH6 q11EdgeS000G037082P01AtanH5 q11EdgeS000G037082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6bd540abbabd09b : q11EdgeS000G037082P01AtanH4 = N3.frac (3321683605448305360950935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanH4_exact : hsum (-q11EdgeS000G037082P01AtanDown ^ 2) 4 2 = q11EdgeS000G037082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge8 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (-318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P01AtanH4 = N3.frac (3321683605448305360950935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6bd540abbabd09b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-318044276880541054561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-318044276880541054561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH5) = N3.frac (-318044276880541054561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-318044276880541054561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321683605448305360950935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH5)) = N3.frac (3321683605448305360950935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321683605448305360950935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321683605448305360950935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH5)) = q11EdgeS000G037082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P01AtanDown ^ 2) 4 1 q11EdgeS000G037082P01AtanH5 q11EdgeS000G037082P01AtanH4 q11EdgeS000G037082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_581a02ea751adb1d : q11EdgeS000G037082P01AtanH3 = N3.frac (9035646283762716523353629942742900161738329857919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanH3_exact : hsum (-q11EdgeS000G037082P01AtanDown ^ 2) 3 3 = q11EdgeS000G037082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge8 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (-318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P01AtanH3 = N3.frac (9035646283762716523353629942742900161738329857919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_581a02ea751adb1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P01AtanH4 = N3.frac (3321683605448305360950935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6bd540abbabd09b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-318044276880541054561 : Int) * (3321683605448305360950935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1056442460320754718809994241300146054678964535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH4) = N3.frac (-1056442460320754718809994241300146054678964535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1056442460320754718809994241300146054678964535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035646283762716523353629942742900161738329857919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH4)) = N3.frac (9035646283762716523353629942742900161738329857919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035646283762716523353629942742900161738329857919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035646283762716523353629942742900161738329857919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH4)) = q11EdgeS000G037082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P01AtanDown ^ 2) 3 2 q11EdgeS000G037082P01AtanH4 q11EdgeS000G037082P01AtanH3 q11EdgeS000G037082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1cc4b210528319bc : q11EdgeS000G037082P01AtanH2 = N3.frac (19117272195361104512570104023303517094043521423964193342622162800587055717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanH2_exact : hsum (-q11EdgeS000G037082P01AtanDown ^ 2) 2 4 = q11EdgeS000G037082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge8 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (-318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P01AtanH2 = N3.frac (19117272195361104512570104023303517094043521423964193342622162800587055717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1cc4b210528319bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P01AtanH3 = N3.frac (9035646283762716523353629942742900161738329857919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_581a02ea751adb1d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-318044276880541054561 : Int) * (9035646283762716523353629942742900161738329857919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2873735588467661239807845385679492030190529378423637657670869556918559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH3) = N3.frac (-2873735588467661239807845385679492030190529378423637657670869556918559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2873735588467661239807845385679492030190529378423637657670869556918559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19117272195361104512570104023303517094043521423964193342622162800587055717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH3)) = N3.frac (19117272195361104512570104023303517094043521423964193342622162800587055717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19117272195361104512570104023303517094043521423964193342622162800587055717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19117272195361104512570104023303517094043521423964193342622162800587055717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH3)) = q11EdgeS000G037082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P01AtanDown ^ 2) 2 3 q11EdgeS000G037082P01AtanH3 q11EdgeS000G037082P01AtanH2 q11EdgeS000G037082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c5070f239dd8de5 : q11EdgeS000G037082P01AtanH1 = N3.frac (9630892620709991439743170696169122485055620950681559935921638416149172346092489879465977734195643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanH1_exact : hsum (-q11EdgeS000G037082P01AtanDown ^ 2) 1 5 = q11EdgeS000G037082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge8 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (-318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P01AtanH1 = N3.frac (9630892620709991439743170696169122485055620950681559935921638416149172346092489879465977734195643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1c5070f239dd8de5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P01AtanH2 = N3.frac (19117272195361104512570104023303517094043521423964193342622162800587055717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1cc4b210528319bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-318044276880541054561 : Int) * (19117272195361104512570104023303517094043521423964193342622162800587055717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-6080139011302096062493642213036469499549843544744553487865712892483057331884477082933243975237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH2) = N3.frac (-6080139011302096062493642213036469499549843544744553487865712892483057331884477082933243975237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-6080139011302096062493642213036469499549843544744553487865712892483057331884477082933243975237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9630892620709991439743170696169122485055620950681559935921638416149172346092489879465977734195643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH2)) = N3.frac (9630892620709991439743170696169122485055620950681559935921638416149172346092489879465977734195643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9630892620709991439743170696169122485055620950681559935921638416149172346092489879465977734195643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9630892620709991439743170696169122485055620950681559935921638416149172346092489879465977734195643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH2)) = q11EdgeS000G037082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P01AtanDown ^ 2) 1 4 q11EdgeS000G037082P01AtanH2 q11EdgeS000G037082P01AtanH1 q11EdgeS000G037082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c58867ff350f5c07 : q11EdgeS000G037082P01AtanH0 = N3.frac (8734725843833171861936976889406939538668365553197630651213188915285060342743994295824159981022067326971398778292128038437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanH0_exact : hsum (-q11EdgeS000G037082P01AtanDown ^ 2) 0 6 = q11EdgeS000G037082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge8 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (-318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P01AtanH0 = N3.frac (8734725843833171861936976889406939538668365553197630651213188915285060342743994295824159981022067326971398778292128038437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c58867ff350f5c07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P01AtanH1 = N3.frac (9630892620709991439743170696169122485055620950681559935921638416149172346092489879465977734195643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1c5070f239dd8de5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-318044276880541054561 : Int) * (9630892620709991439743170696169122485055620950681559935921638416149172346092489879465977734195643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3063050279267848178023043200908258746117427420786801871024630040470917303227129363067703661211565533879044838311477723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH1) = N3.frac (-3063050279267848178023043200908258746117427420786801871024630040470917303227129363067703661211565533879044838311477723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3063050279267848178023043200908258746117427420786801871024630040470917303227129363067703661211565533879044838311477723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734725843833171861936976889406939538668365553197630651213188915285060342743994295824159981022067326971398778292128038437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH1)) = N3.frac (8734725843833171861936976889406939538668365553197630651213188915285060342743994295824159981022067326971398778292128038437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734725843833171861936976889406939538668365553197630651213188915285060342743994295824159981022067326971398778292128038437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734725843833171861936976889406939538668365553197630651213188915285060342743994295824159981022067326971398778292128038437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P01AtanDown ^ 2)) * q11EdgeS000G037082P01AtanH1)) = q11EdgeS000G037082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P01AtanDown ^ 2) 0 5 q11EdgeS000G037082P01AtanH1 q11EdgeS000G037082P01AtanH0 q11EdgeS000G037082P01AtanH1_exact hBridge33
theorem q11EdgeS000G037082P01AtanP0_exact : (q11EdgeS000G037082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5d52c045944afe15 : q11EdgeS000G037082P01AtanP1 = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanP1_exact : (q11EdgeS000G037082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G037082P01AtanP1 = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d52c045944afe15
  have hBridge2 : q11EdgeS000G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge10 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (318044276880541054561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P01AtanP0 * (q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318044276880541054561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (318044276880541054561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P01AtanP0 * (q11EdgeS000G037082P01AtanDown ^ 2)) = q11EdgeS000G037082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01AtanDown ^ 2) 0 q11EdgeS000G037082P01AtanP0 q11EdgeS000G037082P01AtanP1 q11EdgeS000G037082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c6b64be34681a54 : q11EdgeS000G037082P01AtanP2 = N3.frac (101152162056466261147612034439397978902721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanP2_exact : (q11EdgeS000G037082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G037082P01AtanP2 = N3.frac (101152162056466261147612034439397978902721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c6b64be34681a54
  have hBridge2 : q11EdgeS000G037082P01AtanP1 = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d52c045944afe15
  have hBridge3 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge10 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (318044276880541054561 : Int) * (318044276880541054561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (101152162056466261147612034439397978902721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P01AtanP1 * (q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (101152162056466261147612034439397978902721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101152162056466261147612034439397978902721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (101152162056466261147612034439397978902721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P01AtanP1 * (q11EdgeS000G037082P01AtanDown ^ 2)) = q11EdgeS000G037082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01AtanDown ^ 2) 1 q11EdgeS000G037082P01AtanP1 q11EdgeS000G037082P01AtanP2 q11EdgeS000G037082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dd582bfb5f17af14 : q11EdgeS000G037082P01AtanP3 = N3.frac (32170866236152114593445170642200518968141321663969978972360481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanP3_exact : (q11EdgeS000G037082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G037082P01AtanP3 = N3.frac (32170866236152114593445170642200518968141321663969978972360481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dd582bfb5f17af14
  have hBridge2 : q11EdgeS000G037082P01AtanP2 = N3.frac (101152162056466261147612034439397978902721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c6b64be34681a54
  have hBridge3 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge10 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101152162056466261147612034439397978902721 : Int) * (318044276880541054561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (32170866236152114593445170642200518968141321663969978972360481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P01AtanP2 * (q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (32170866236152114593445170642200518968141321663969978972360481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32170866236152114593445170642200518968141321663969978972360481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (32170866236152114593445170642200518968141321663969978972360481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P01AtanP2 * (q11EdgeS000G037082P01AtanDown ^ 2)) = q11EdgeS000G037082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01AtanDown ^ 2) 2 q11EdgeS000G037082P01AtanP2 q11EdgeS000G037082P01AtanP3 q11EdgeS000G037082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da349fd6aa502491 : q11EdgeS000G037082P01AtanP4 = N3.frac (10231759888697612793463555489517447437462616296129090188072053752824049011181203841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanP4_exact : (q11EdgeS000G037082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G037082P01AtanP4 = N3.frac (10231759888697612793463555489517447437462616296129090188072053752824049011181203841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da349fd6aa502491
  have hBridge2 : q11EdgeS000G037082P01AtanP3 = N3.frac (32170866236152114593445170642200518968141321663969978972360481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dd582bfb5f17af14
  have hBridge3 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge10 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32170866236152114593445170642200518968141321663969978972360481 : Int) * (318044276880541054561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10231759888697612793463555489517447437462616296129090188072053752824049011181203841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P01AtanP3 * (q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (10231759888697612793463555489517447437462616296129090188072053752824049011181203841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10231759888697612793463555489517447437462616296129090188072053752824049011181203841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10231759888697612793463555489517447437462616296129090188072053752824049011181203841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P01AtanP3 * (q11EdgeS000G037082P01AtanDown ^ 2)) = q11EdgeS000G037082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01AtanDown ^ 2) 3 q11EdgeS000G037082P01AtanP3 q11EdgeS000G037082P01AtanP4 q11EdgeS000G037082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3e3aa9fd2e41ee46 : q11EdgeS000G037082P01AtanP5 = N3.frac (3254152675016157486234189992049046398076086824560397342811693108044451658114407628606710626415643768801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanP5_exact : (q11EdgeS000G037082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G037082P01AtanP5 = N3.frac (3254152675016157486234189992049046398076086824560397342811693108044451658114407628606710626415643768801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3e3aa9fd2e41ee46
  have hBridge2 : q11EdgeS000G037082P01AtanP4 = N3.frac (10231759888697612793463555489517447437462616296129090188072053752824049011181203841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da349fd6aa502491
  have hBridge3 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge10 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10231759888697612793463555489517447437462616296129090188072053752824049011181203841 : Int) * (318044276880541054561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3254152675016157486234189992049046398076086824560397342811693108044451658114407628606710626415643768801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P01AtanP4 * (q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (3254152675016157486234189992049046398076086824560397342811693108044451658114407628606710626415643768801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3254152675016157486234189992049046398076086824560397342811693108044451658114407628606710626415643768801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3254152675016157486234189992049046398076086824560397342811693108044451658114407628606710626415643768801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P01AtanP4 * (q11EdgeS000G037082P01AtanDown ^ 2)) = q11EdgeS000G037082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01AtanDown ^ 2) 4 q11EdgeS000G037082P01AtanP4 q11EdgeS000G037082P01AtanP5 q11EdgeS000G037082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e7dcaf7ccb4f1898 : q11EdgeS000G037082P01AtanP6 = N3.frac (1034964634384392124172559353110393214379016347626786685181478810358777885621353474910143696001046103627621300763741010551361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanP6_exact : (q11EdgeS000G037082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G037082P01AtanP6 = N3.frac (1034964634384392124172559353110393214379016347626786685181478810358777885621353474910143696001046103627621300763741010551361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e7dcaf7ccb4f1898
  have hBridge2 : q11EdgeS000G037082P01AtanP5 = N3.frac (3254152675016157486234189992049046398076086824560397342811693108044451658114407628606710626415643768801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3e3aa9fd2e41ee46
  have hBridge3 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17833795919 : Int) * (17833795919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (318044276880541054561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P01AtanDown ^ 2) = (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanDown) := pow_two q11EdgeS000G037082P01AtanDown
  have hBridge10 : (q11EdgeS000G037082P01AtanDown ^ 2) = N3.frac (318044276880541054561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3254152675016157486234189992049046398076086824560397342811693108044451658114407628606710626415643768801 : Int) * (318044276880541054561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1034964634384392124172559353110393214379016347626786685181478810358777885621353474910143696001046103627621300763741010551361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P01AtanP5 * (q11EdgeS000G037082P01AtanDown ^ 2)) = N3.frac (1034964634384392124172559353110393214379016347626786685181478810358777885621353474910143696001046103627621300763741010551361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1034964634384392124172559353110393214379016347626786685181478810358777885621353474910143696001046103627621300763741010551361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1034964634384392124172559353110393214379016347626786685181478810358777885621353474910143696001046103627621300763741010551361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P01AtanP5 * (q11EdgeS000G037082P01AtanDown ^ 2)) = q11EdgeS000G037082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P01AtanDown ^ 2) 5 q11EdgeS000G037082P01AtanP5 q11EdgeS000G037082P01AtanP6 q11EdgeS000G037082P01AtanP5_exact hBridge19
def q11EdgeS000G037082P01AtanSeries : QI := ⟨((612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Rat) / (45045 * 2 ^ 507)), ((612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G037082P01AtanShifted : QI := ⟨((612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Rat) / (45045 * 2 ^ 507)), ((612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G037082P01AtanPositive : QI := ⟨((553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221 : Rat) / (859165191650390625 * 2 ^ 507)), ((553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G037082P01AtanValue : QI := ⟨((1691453737689 : Rat) / 1099511627776), ((1691453737691 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0aaad8eba22d8ea3 : q11EdgeS000G037082P01AtanSeries.lo = N3.frac (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_574d17df6270b3a2 : q11EdgeS000G037082P01AtanSeries.hi = N3.frac (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanSeries_exact : atser q11EdgeS000G037082P01AtanRatio = q11EdgeS000G037082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082P01AtanRatio q11EdgeS000G037082P01AtanDown q11EdgeS000G037082P01AtanUp q11EdgeS000G037082P01AtanH0 q11EdgeS000G037082P01AtanP6 q11EdgeS000G037082P01AtanSeries
    q11EdgeS000G037082P01AtanDown_exact q11EdgeS000G037082P01AtanUp_exact q11EdgeS000G037082P01AtanH0_exact q11EdgeS000G037082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P01AtanDown = N3.frac (17833795919) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G037082P01AtanUp = N3.frac (35667591839) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082P01AtanH0 = N3.frac (8734725843833171861936976889406939538668365553197630651213188915285060342743994295824159981022067326971398778292128038437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c58867ff350f5c07
  have hBridge7 : q11EdgeS000G037082P01AtanP6 = N3.frac (1034964634384392124172559353110393214379016347626786685181478810358777885621353474910143696001046103627621300763741010551361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e7dcaf7ccb4f1898
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17833795919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17833795919 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17833795919 : Int) * (8734725843833171861936976889406939538668365553197630651213188915285060342743994295824159981022067326971398778292128038437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (155773318107335851668237289885502792674983640297016082908075080876386745862096586734628183011154461744685770162027738801703245738603 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanH0) = N3.frac (155773318107335851668237289885502792674983640297016082908075080876386745862096586734628183011154461744685770162027738801703245738603) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17833795919 : Int) * (1034964634384392124172559353110393214379016347626786685181478810358777885621353474910143696001046103627621300763741010551361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (18457348072993699341364330243285410463077793859540873721272994582561347982421542380108989537447032622605123849237876017143797741695759 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanP6) = N3.frac (18457348072993699341364330243285410463077793859540873721272994582561347982421542380108989537447032622605123849237876017143797741695759) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18457348072993699341364330243285410463077793859540873721272994582561347982421542380108989537447032622605123849237876017143797741695759 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (18457348072993699341364330243285410463077793859540873721272994582561347982421542380108989537447032622605123849237876017143797741695759 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanP6) / (13 : Rat)) = N3.frac (18457348072993699341364330243285410463077793859540873721272994582561347982421542380108989537447032622605123849237876017143797741695759) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((155773318107335851668237289885502792674983640297016082908075080876386745862096586734628183011154461744685770162027738801703245738603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (18457348072993699341364330243285410463077793859540873721272994582561347982421542380108989537447032622605123849237876017143797741695759 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanH0) - ((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanP6) / (13 : Rat))) = N3.frac (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((155773318107335851668237289885502792674983640297016082908075080876386745862096586734628183011154461744685770162027738801703245738603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (18457348072993699341364330243285410463077793859540873721272994582561347982421542380108989537447032622605123849237876017143797741695759 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (612034755367754388654787111199135709961832133796202166546249814361631488397342084635063830523842813002055839884839632929002637231316466036460071641509369351 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanH0) + ((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanP6) / (13 : Rat))) = N3.frac (612034755367754388654787111199135709961832133796202166546249814361631488397342084635063830523842813002055839884839632929002637231316466036460071641509369351) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35667591839 : Int) * 549755813888 - (17833795919 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G037082P01AtanUp - q11EdgeS000G037082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((612034755367754388654787111199135709961832133796202166546249814361631488397342084635063830523842813002055839884839632929002637231316466036460071641509369351 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanH0) + ((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P01AtanUp - q11EdgeS000G037082P01AtanDown)) = N3.frac (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082P01AtanSeries.lo = N3.frac (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0aaad8eba22d8ea3
  have hBridge52 : q11EdgeS000G037082P01AtanSeries.hi = N3.frac (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_574d17df6270b3a2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanH0) - ((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanP6) / (13 : Rat))) = q11EdgeS000G037082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanH0) + ((q11EdgeS000G037082P01AtanDown * q11EdgeS000G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P01AtanUp - q11EdgeS000G037082P01AtanDown)) = q11EdgeS000G037082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_24e9cc8a899f7f44 : q11EdgeS000G037082P01AtanShifted.lo = N3.frac (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eacf72d3bd4395bc : q11EdgeS000G037082P01AtanShifted.hi = N3.frac (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanShifted_exact : atanS q11EdgeS000G037082P01AtanReduced = q11EdgeS000G037082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082P01AtanReduced q11EdgeS000G037082P01AtanRatio q11EdgeS000G037082P01AtanIndex q11EdgeS000G037082P01AtanSeries q11EdgeS000G037082P01AtanShifted
    q11EdgeS000G037082P01AtanIndex_exact q11EdgeS000G037082P01AtanRatio_exact q11EdgeS000G037082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P01AtanSeries.lo = N3.frac (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0aaad8eba22d8ea3
  have hBridge5 : q11EdgeS000G037082P01AtanSeries.hi = N3.frac (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_574d17df6270b3a2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082P01AtanSeries.lo) = N3.frac (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082P01AtanSeries.hi) = N3.frac (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082P01AtanShifted.lo = N3.frac (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24e9cc8a899f7f44
  have hBridge17 : q11EdgeS000G037082P01AtanShifted.hi = N3.frac (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eacf72d3bd4395bc
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082P01AtanSeries.lo) = q11EdgeS000G037082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082P01AtanSeries.hi) = q11EdgeS000G037082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_86a31603bcf30694 : q11EdgeS000G037082P01AtanPositive.lo = N3.frac (553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c92bc7a546f641fb : q11EdgeS000G037082P01AtanPositive.hi = N3.frac (553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P01AtanPositive_exact : atanP q11EdgeS000G037082P01AtanMagnitude = q11EdgeS000G037082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082P01AtanMagnitude q11EdgeS000G037082P01AtanReduced q11EdgeS000G037082P01AtanShifted q11EdgeS000G037082P01AtanPositive
    q11EdgeS000G037082P01AtanReduced_exact q11EdgeS000G037082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P01AtanMagnitude = N3.frac (1269353301842897832503) (41177168412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41177168412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41177168412499999999 rfl
  have hInt7 : (1 : Int) * 41177168412500000000 < (1269353301842897832503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228176133430397832502 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082P01AtanShifted.lo = N3.frac (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24e9cc8a899f7f44
  have hBridge24 : q11EdgeS000G037082P01AtanShifted.hi = N3.frac (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eacf72d3bd4395bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (612034755384919813880493150025134739163008058630485077109768323332633774194012600989450591065629823306315482931823813118500166690340569315814751916365551111 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P01AtanShifted.hi) = N3.frac (553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (612034755367754388526877689053289373526177325210234272037120702915013233508920232177913689005661524307900542390331696854349128956097985237653553291557759481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P01AtanShifted.lo) = N3.frac (553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082P01AtanPositive.lo = N3.frac (553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86a31603bcf30694
  have hBridge46 : q11EdgeS000G037082P01AtanPositive.hi = N3.frac (553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c92bc7a546f641fb
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P01AtanShifted.hi) = q11EdgeS000G037082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P01AtanShifted.lo) = q11EdgeS000G037082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082P01AtanValue_exact : atanI q11EdgeS000G037082P01AtanArgument = q11EdgeS000G037082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082P01AtanArgument q11EdgeS000G037082P01AtanMagnitude q11EdgeS000G037082P01AtanPositive q11EdgeS000G037082P01AtanValue
    q11EdgeS000G037082P01AtanMagnitude_exact q11EdgeS000G037082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P01AtanArgument = N3.frac (1269353301842897832503) (41177168412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41177168412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41177168412499999999 rfl
  have hInt7 : (0 : Int) * 41177168412500000000 ≤ (1269353301842897832503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269353301842897832503 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P01AtanPositive.lo = N3.frac (553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86a31603bcf30694
  have hBridge10 : q11EdgeS000G037082P01AtanPositive.hi = N3.frac (553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c92bc7a546f641fb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691453737689 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 62714077937302069902863199738662894568423734430912793120587884198725617132319990119045778202241449409666433498744186828603082339308616278138678204918865742201263275114496 rfl
  have hInt13 : (553789570942774129037569173691607957567342108596847170200092183204809497512100324904433536948971290332729928099545062021762718755686121231179772877049666927197660393851221 : Int) * 1099511627776 < ((1691453737689 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 297270980492096637457351961134382036612237010110126888134965972431866050004029046318251344133745739943023241028907042171910080065743648199613234698556334257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G037082P01AtanPositive.lo) = N3.frac (1691453737689) 1099511627776 := root129_rdn_cert (1691453737689 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691453737691 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62714082598795862466655774738428643490797841307175100213284778819873346096175199225758505631801627608698915792356527710940190382901315660978175437260607210190240871350271 rfl
  have hInt17 : (553789570943101533545167733722140063211168917079058365106557155712945995903979373805116114540862758014733593210688882632377924897608484280749317117435062214697198766962347 : Int) * 1099511627776 ≤ (1691453737691 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297270975830602844893559386134616287689862903233864581042269077810718321040173837211538616704185561743990758735294701289572972022150948816773737466214592789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G037082P01AtanPositive.hi) = N3.frac (1691453737691) 1099511627776 := root129_rup_cert (1691453737691 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082P01AtanValue.lo = N3.frac (1691453737689) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G037082P01AtanValue.hi = N3.frac (1691453737691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691453737689 : Int) * 1099511627776 = (1691453737689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082P01AtanPositive.lo) = q11EdgeS000G037082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691453737691 : Int) * 1099511627776 = (1691453737691 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082P01AtanPositive.hi) = q11EdgeS000G037082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082P01 : EV := ⟨⟨((-67462824079 : Rat) / 137438953472), ((-539702592629 : Rat) / 1099511627776)⟩, ⟨((1557369594735 : Rat) / 2199023255552), ((1557369594737 : Rat) / 2199023255552)⟩, ⟨((1691453737689 : Rat) / 1099511627776), ((1691453737691 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G037082P01AtU_exact : edge q11EdgeS000G037082P01U q11EdgeS000G037082Y = q11EdgeS000G037082P01 := by
  refine q11Edge082_exact q11EdgeS000G037082P01U q11EdgeS000G037082Y q11EdgeS000G037082P01LogArgument q11EdgeS000G037082P01AtanArgument q11EdgeS000G037082P01LogValue q11EdgeS000G037082P01AtanValue q11EdgeS000G037082P01
    q11EdgeS000G037082P01LogArgument_exact q11EdgeS000G037082P01AtanArgument_exact q11EdgeS000G037082P01LogValue_exact q11EdgeS000G037082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P01U = N3.frac (1269353301842897832503) (625517323223728422500) := rfl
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
  have hInt17 : 0 < (625517323223728422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625517323223728422499 rfl
  have hInt18 : (0 : Int) * 625517323223728422500 ≤ (1269353301842897832503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269353301842897832503 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082P01LogValue.lo = N3.frac (1557369594735) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082P01LogValue.hi = N3.frac (1557369594737) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1557369594735 : Int) * (2199023255552 : Int) = (1557369594735 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.lo) = N3.frac (1557369594735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1557369594737 : Int) * (2199023255552 : Int) = (1557369594737 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.hi) = N3.frac (1557369594737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082P01AtanValue.lo = N3.frac (1691453737689) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G037082P01AtanValue.hi = N3.frac (1691453737691) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1557369594735 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641653660817 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.lo) - (1 : Rat)) = N3.frac (-641653660817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (105809780039970456253958717440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269353301842897832503 : Int) * (-641653660817 : Int) * (105809780039970456253958717440000 : Int) = (-62652707153664752833635726164227 : Int) * 625517323223728422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.lo) - (1 : Rat))) = N3.frac (-62652707153664752833635726164227) (105809780039970456253958717440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (1691453737689 : Int) * (4298522314123799785317072896 : Int) = (435307971367328447179453125 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082P01AtanValue.lo) = N3.frac (435307971367328447179453125) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (105809780039970456253958717440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-62652707153664752833635726164227 : Int) * 4298522314123799785317072896 + (435307971367328447179453125 : Int) * 105809780039970456253958717440000) * (1375527140519615931301463326720000 : Int) = (-675186642160096683739839440134951 : Int) * 105809780039970456253958717440000 * 4298522314123799785317072896 := rfl
  have hBridge57 : ((q11EdgeS000G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P01AtanValue.lo)) = N3.frac (-675186642160096683739839440134951) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1557369594737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641653660815 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.hi) - (1 : Rat)) = N3.frac (-641653660815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (275105428103923186260292665344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269353301842897832503 : Int) * (-641653660815 : Int) * (275105428103923186260292665344000 : Int) = (-162897038599020616046715728893989 : Int) * 625517323223728422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.hi) - (1 : Rat))) = N3.frac (-162897038599020616046715728893989) (275105428103923186260292665344000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (1691453737691 : Int) * (4298522314123799785317072896 : Int) = (435307971367843161784609375 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082P01AtanValue.hi) = N3.frac (435307971367843161784609375) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (275105428103923186260292665344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (275105428103923186260292665344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-162897038599020616046715728893989 : Int) * 4298522314123799785317072896 + (435307971367843161784609375 : Int) * 275105428103923186260292665344000) * (275105428103923186260292665344000 : Int) = (-135037328431478653692500728893989 : Int) * 275105428103923186260292665344000 * 4298522314123799785317072896 := rfl
  have hBridge77 : ((q11EdgeS000G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P01AtanValue.hi)) = N3.frac (-135037328431478653692500728893989) (275105428103923186260292665344000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375527140519615931301463326720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-539702592632 : Int) * 1375527140519615931301463326720000 ≤ (-675186642160096683739839440134951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58564243960625282587201607041024 rfl
  have hInt80 : (-675186642160096683739839440134951 : Int) * 1099511627776 < ((-539702592632 : Int)+1) * 1375527140519615931301463326720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1316962896558990648714261719678975 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P01AtanValue.lo))) = N3.frac (-539702592632) 1099511627776 := root129_rdn_cert (-539702592632 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (275105428103923186260292665344000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-539702592629 : Int)-1) * 275105428103923186260292665344000 < (-135037328431478653692500728893989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55989299011876118433429282881535 rfl
  have hInt84 : (-135037328431478653692500728893989 : Int) * 1099511627776 ≤ (-539702592629 : Int) * 275105428103923186260292665344000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219116129092047067826863382462464 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P01AtanValue.hi))) = N3.frac (-539702592629) 1099511627776 := root129_rup_cert (-539702592629 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082P01.g.lo = N3.frac (-67462824079) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-539702592632 : Int) * 137438953472 = (-67462824079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P01AtanValue.lo))) = q11EdgeS000G037082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082P01.g.hi = N3.frac (-539702592629) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-539702592629 : Int) * 1099511627776 = (-539702592629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P01AtanValue.hi))) = q11EdgeS000G037082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082P01.l.lo = N3.frac (1557369594735) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1557369594735 : Int) * 2199023255552 = (1557369594735 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.lo) = q11EdgeS000G037082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082P01.l.hi = N3.frac (1557369594737) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1557369594737 : Int) * 2199023255552 = (1557369594737 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P01LogValue.hi) = q11EdgeS000G037082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082P01.a.lo = N3.frac (1691453737689) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691453737689 : Int) * 1099511627776 = (1691453737689 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G037082P01AtanValue.lo = q11EdgeS000G037082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082P01.a.hi = N3.frac (1691453737691) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691453737691 : Int) * 1099511627776 = (1691453737691 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G037082P01AtanValue.hi = q11EdgeS000G037082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082P01_exact : edge (q11EdgeS000G037082X - pinnedEdge 1) q11EdgeS000G037082Y = q11EdgeS000G037082P01 := by
  rw [q11EdgeS000G037082P01U_exact]
  exact q11EdgeS000G037082P01AtU_exact

end Li2Lean.P0.Q11Data
end
