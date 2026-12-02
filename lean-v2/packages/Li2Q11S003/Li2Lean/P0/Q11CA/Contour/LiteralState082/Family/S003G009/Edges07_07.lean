/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G009.Coordinates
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
def q11EdgeS003G009082P07U : Rat := ((792396605019331825187 : Rat) / 631648678623485080625)
def q11EdgeS003G009082P07LogArgument : Rat := ((649683839377049289859614862235060727584969 : Rat) / 398980053206794738247742973261962750390625)
def q11EdgeS003G009082P07AtanArgument : Rat := ((792396605019331825187 : Rat) / 147619306768750000000)
theorem q11EdgeS003G009082P07U_exact : q11EdgeS003G009082X - pinnedEdge 7 = q11EdgeS003G009082P07U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (631648678623485080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 32 - (36 : Int) * 5053189428987880645000) * (631648678623485080625 : Int) = (792396605019331825187 : Int) * 5053189428987880645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G009082X - pinnedEdge 7) = N3.frac (792396605019331825187) (631648678623485080625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082P07U = N3.frac (792396605019331825187) (631648678623485080625) := rfl
  have hInt9 : (631648678623485080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (631648678623485080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (792396605019331825187 : Int) * 631648678623485080625 = (792396605019331825187 : Int) * 631648678623485080625 := rfl
  have hBridge12 : (q11EdgeS003G009082X - pinnedEdge 7) = q11EdgeS003G009082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082P07LogArgument_exact : q11EdgeS003G009082P07U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082P07LogArgument := by
  have hBridge1 : q11EdgeS003G009082P07U = N3.frac (792396605019331825187) (631648678623485080625) := rfl
  have hInt2 : (631648678623485080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (631648678623485080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398980053206794738247742973261962750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (792396605019331825187 : Int) * (792396605019331825187 : Int) * (398980053206794738247742973261962750390625 : Int) = (627892379646162970293638299735060727584969 : Int) * 631648678623485080625 * 631648678623485080625 := rfl
  have hBridge6 : (q11EdgeS003G009082P07U * q11EdgeS003G009082P07U) = N3.frac (627892379646162970293638299735060727584969) (398980053206794738247742973261962750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07U ^ 2) = (q11EdgeS003G009082P07U * q11EdgeS003G009082P07U) := pow_two q11EdgeS003G009082P07U
  have hBridge8 : (q11EdgeS003G009082P07U ^ 2) = N3.frac (627892379646162970293638299735060727584969) (398980053206794738247742973261962750390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236190890830000000 : Int) * (236190890830000000 : Int) * (1021388936209394529914222011550624641 : Int) = (55786136911068978088900000000000000 : Int) * 1010637885797576129 * 1010637885797576129 := rfl
  have hBridge14 : (q11EdgeS003G009082Y * q11EdgeS003G009082Y) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G009082Y ^ 2) = (q11EdgeS003G009082Y * q11EdgeS003G009082Y) := pow_two q11EdgeS003G009082Y
  have hBridge16 : (q11EdgeS003G009082Y ^ 2) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := hBridge15.trans hBridge14
  have hInt17 : (398980053206794738247742973261962750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398980053206794738247742973261962750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((627892379646162970293638299735060727584969 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 398980053206794738247742973261962750390625) * (398980053206794738247742973261962750390625 : Int) = (649683839377049289859614862235060727584969 : Int) * 398980053206794738247742973261962750390625 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082P07U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (649683839377049289859614862235060727584969) (398980053206794738247742973261962750390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082P07LogArgument = N3.frac (649683839377049289859614862235060727584969) (398980053206794738247742973261962750390625) := rfl
  have hInt23 : (398980053206794738247742973261962750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (398980053206794738247742973261962750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (649683839377049289859614862235060727584969 : Int) * 398980053206794738247742973261962750390625 = (649683839377049289859614862235060727584969 : Int) * 398980053206794738247742973261962750390625 := rfl
  have hBridge26 : ((q11EdgeS003G009082P07U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082P07AtanArgument_exact : q11EdgeS003G009082P07U / q11EdgeS003G009082Y = q11EdgeS003G009082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G009082P07U = N3.frac (792396605019331825187) (631648678623485080625) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (631648678623485080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147619306768750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (792396605019331825187 : Int) * 1010637885797576129 * (147619306768750000000 : Int) = (792396605019331825187 : Int) * 631648678623485080625 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082P07U / q11EdgeS003G009082Y) = N3.frac (792396605019331825187) (147619306768750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082P07AtanArgument = N3.frac (792396605019331825187) (147619306768750000000) := rfl
  have hInt10 : (147619306768750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (147619306768750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (792396605019331825187 : Int) * 147619306768750000000 = (792396605019331825187 : Int) * 147619306768750000000 := rfl
  have hBridge13 : (q11EdgeS003G009082P07U / q11EdgeS003G009082Y) = q11EdgeS003G009082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082P07LogK : Int := 1
def q11EdgeS003G009082P07LogDown : Rat := ((447600656995 : Rat) / 549755813888)
def q11EdgeS003G009082P07LogUp : Rat := ((895201313991 : Rat) / 1099511627776)
def q11EdgeS003G009082P07LogY : Rat := ((-102155156893 : Rat) / 997356470883)
theorem q11EdgeS003G009082P07LogK_exact : logRed q11EdgeS003G009082P07LogArgument = q11EdgeS003G009082P07LogK := by
  have hBridge1 : q11EdgeS003G009082P07LogArgument = N3.frac (649683839377049289859614862235060727584969) (398980053206794738247742973261962750390625) := rfl
  have hInt2 : (398980053206794738247742973261962750390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23300644087379816728281828590738611765746 : Int) * 649683839377049289859614862235060727584969 + (37941876514816347640956173247172047204067 : Int) * 398980053206794738247742973261962750390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082P07LogArgument.num = (649683839377049289859614862235060727584969 : Int) ∧ q11EdgeS003G009082P07LogArgument.den = (398980053206794738247742973261962750390625 : Nat) := N3.canonical hInt2 (-23300644087379816728281828590738611765746) (37941876514816347640956173247172047204067) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 649683839377049289859614862235060727584969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (649683839377049289859614862235060727584969 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 649683839377049289859614862235060727584969 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 398980053206794738247742973261962750390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (398980053206794738247742973261962750390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 398980053206794738247742973261962750390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (398980053206794738247742973261962750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398980053206794738247742973261962750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (649683839377049289859614862235060727584969 : Int) * 1 * (398980053206794738247742973261962750390625 : Int) = (649683839377049289859614862235060727584969 : Int) * 398980053206794738247742973261962750390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082P07LogArgument / pow2z (0 : Int)) = N3.frac (649683839377049289859614862235060727584969) (398980053206794738247742973261962750390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (398980053206794738247742973261962750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398980053206794738247742973261962750390624 rfl
  have hInt41 : (4 : Int) * 398980053206794738247742973261962750390625 < (649683839377049289859614862235060727584969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353131305303968916587872693657331181192406 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G009082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G009082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 649683839377049289859614862235060727584969 : Int) - (Nat.log2 398980053206794738247742973261962750390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G009082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G009082P07LogDown_exact : rdn (q11EdgeS003G009082P07LogArgument / pow2z q11EdgeS003G009082P07LogK) = q11EdgeS003G009082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P07LogArgument = N3.frac (649683839377049289859614862235060727584969) (398980053206794738247742973261962750390625) := rfl
  have hInt10 : (398980053206794738247742973261962750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (797960106413589476495485946523925500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (649683839377049289859614862235060727584969 : Int) * 1 * (797960106413589476495485946523925500781250 : Int) = (649683839377049289859614862235060727584969 : Int) * 398980053206794738247742973261962750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P07LogArgument / pow2z q11EdgeS003G009082P07LogK) = N3.frac (649683839377049289859614862235060727584969) (797960106413589476495485946523925500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (797960106413589476495485946523925500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (895201313990 : Int) * 797960106413589476495485946523925500781250 ≤ (649683839377049289859614862235060727584969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175264758134748068716628852916398985811444 rfl
  have hInt18 : (649683839377049289859614862235060727584969 : Int) * 1099511627776 < ((895201313990 : Int)+1) * 797960106413589476495485946523925500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622695348278841407778857093607526514969805 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082P07LogArgument / pow2z q11EdgeS003G009082P07LogK)) = N3.frac (895201313990) 1099511627776 := root129_rdn_cert (895201313990 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P07LogDown = N3.frac (447600656995) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (895201313990 : Int) * 549755813888 = (447600656995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082P07LogArgument / pow2z q11EdgeS003G009082P07LogK)) = q11EdgeS003G009082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P07LogUp_exact : rup (q11EdgeS003G009082P07LogArgument / pow2z q11EdgeS003G009082P07LogK) = q11EdgeS003G009082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P07LogArgument = N3.frac (649683839377049289859614862235060727584969) (398980053206794738247742973261962750390625) := rfl
  have hInt10 : (398980053206794738247742973261962750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (797960106413589476495485946523925500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (649683839377049289859614862235060727584969 : Int) * 1 * (797960106413589476495485946523925500781250 : Int) = (649683839377049289859614862235060727584969 : Int) * 398980053206794738247742973261962750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P07LogArgument / pow2z q11EdgeS003G009082P07LogK) = N3.frac (649683839377049289859614862235060727584969) (797960106413589476495485946523925500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (797960106413589476495485946523925500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((895201313991 : Int)-1) * 797960106413589476495485946523925500781250 < (649683839377049289859614862235060727584969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175264758134748068716628852916398985811443 rfl
  have hInt18 : (649683839377049289859614862235060727584969 : Int) * 1099511627776 ≤ (895201313991 : Int) * 797960106413589476495485946523925500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 622695348278841407778857093607526514969806 rfl
  have hBridge19 : (rup (q11EdgeS003G009082P07LogArgument / pow2z q11EdgeS003G009082P07LogK)) = N3.frac (895201313991) 1099511627776 := root129_rup_cert (895201313991 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P07LogUp = N3.frac (895201313991) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (895201313991 : Int) * 1099511627776 = (895201313991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082P07LogArgument / pow2z q11EdgeS003G009082P07LogK)) = q11EdgeS003G009082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P07LogY_exact : logCoordinate q11EdgeS003G009082P07LogDown = q11EdgeS003G009082P07LogY := by
  have hBridge1 : q11EdgeS003G009082P07LogDown = N3.frac (447600656995) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((447600656995 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-102155156893 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082P07LogDown - (1 : Rat)) = N3.frac (-102155156893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((447600656995 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (997356470883 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082P07LogDown + (1 : Rat)) = N3.frac (997356470883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102155156893 : Int) * 549755813888 * (997356470883 : Int) = (-102155156893 : Int) * 549755813888 * (997356470883 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082P07LogDown - (1 : Rat)) / (q11EdgeS003G009082P07LogDown + (1 : Rat))) = N3.frac (-102155156893) (997356470883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082P07LogDown = ((q11EdgeS003G009082P07LogDown - (1 : Rat)) / (q11EdgeS003G009082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082P07LogDown = N3.frac (-102155156893) (997356470883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt23 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102155156893 : Int) * 997356470883 = (-102155156893 : Int) * 997356470883 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082P07LogDown = q11EdgeS003G009082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082P07LogH0 : Rat := ((13935634577922249418853342743481642999239822366059052747794614189047371224401473812384180274051594853786118902821512300164 : Rat) / 13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995)
def q11EdgeS003G009082P07LogH1 : Rat := ((4683005557179159724967003710750009494141666381493094669167816546611170536921696818197676601463281 : Rat) / 13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955)
def q11EdgeS003G009082P07LogH2 : Rat := ((2828123091322853200559102953348520170085563509443212814774951188774825504 : Rat) / 14034580107268521332218669745480976964028852408527772496402703287120485595)
def q11EdgeS003G009082P07LogH3 : Rat := ((406434038521582808300429374997574949787738331173 : Rat) / 2821815404280981369987030682798520171866327712871)
def q11EdgeS003G009082P07LogH4 : Rat := ((136244942158674292636020 : Rat) / 1215768803348235188310731)
def q11EdgeS003G009082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P07LogP1 : Rat := ((10435676079833445413449 : Rat) / 994719930012192426799689)
def q11EdgeS003G009082P07LogP2 : Rat := ((108903335243207946970258619630141174550075601 : Rat) / 989467739163460999865582187474805774550530496721)
def q11EdgeS003G009082P07LogP3 : Rat := ((1136479930611627804687978901649533744789286575682374714829652157849 : Rat) / 984243280250000197324426189942821761113711727351298330916553217538319769)
def q11EdgeS003G009082P07LogP4 : Rat := ((11859936427094538106278724449925809738126333373348365112917589807058884308374314815511201 : Rat) / 979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841)
def q11EdgeS003G009082P07LogP5 : Rat := ((123766454880575808406205507606520363010870993058799722279576960886902432528739076469327227656726698075735542249 : Rat) / 973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449)
def q11EdgeS003G009082P07LogP6 : Rat := ((1291586632683010349689784439443714455723320117576524243536317184669954736482273159951348693043310884970842258901711163395502012306801 : Rat) / 968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361)
theorem q11EdgeS003G009082P07LogH6_exact : hsum (q11EdgeS003G009082P07LogY ^ 2) 6 0 = q11EdgeS003G009082P07LogH6 := by
  have hBridge1 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt2 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge6 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge8 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082P07LogH5_exact : hsum (q11EdgeS003G009082P07LogY ^ 2) 5 1 = q11EdgeS003G009082P07LogH5 := by
  have hBridge1 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt2 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge6 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge8 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10435676079833445413449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 994719930012192426799689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH6)) = q11EdgeS003G009082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 5 0 q11EdgeS003G009082P07LogH6 q11EdgeS003G009082P07LogH5 q11EdgeS003G009082P07LogH6_exact hBridge32
theorem q11EdgeS003G009082P07LogH4_exact : hsum (q11EdgeS003G009082P07LogY ^ 2) 4 2 = q11EdgeS003G009082P07LogH4 := by
  have hBridge1 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt2 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge6 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge8 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P07LogH4 = N3.frac (136244942158674292636020) (1215768803348235188310731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10941919230134116694796579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10435676079833445413449 : Int) * (1 : Int) * (10941919230134116694796579 : Int) = (10435676079833445413449 : Int) * 994719930012192426799689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH5) = N3.frac (10435676079833445413449) (10941919230134116694796579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10941919230134116694796579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1215768803348235188310731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10941919230134116694796579 + (10435676079833445413449 : Int) * 9) * (1215768803348235188310731 : Int) = (136244942158674292636020 : Int) * 9 * 10941919230134116694796579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH5)) = N3.frac (136244942158674292636020) (1215768803348235188310731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1215768803348235188310731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1215768803348235188310731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136244942158674292636020 : Int) * 1215768803348235188310731 = (136244942158674292636020 : Int) * 1215768803348235188310731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH5)) = q11EdgeS003G009082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 4 1 q11EdgeS003G009082P07LogH5 q11EdgeS003G009082P07LogH4 q11EdgeS003G009082P07LogH5_exact hBridge32
theorem q11EdgeS003G009082P07LogH3_exact : hsum (q11EdgeS003G009082P07LogY ^ 2) 3 3 = q11EdgeS003G009082P07LogH3 := by
  have hBridge1 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt2 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge6 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge8 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P07LogH3 = N3.frac (406434038521582808300429374997574949787738331173) (2821815404280981369987030682798520171866327712871) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P07LogH4 = N3.frac (136244942158674292636020) (1215768803348235188310731) := rfl
  have hInt19 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1215768803348235188310731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (403116486325854481426718668971217167409475387553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10435676079833445413449 : Int) * (136244942158674292636020 : Int) * (403116486325854481426718668971217167409475387553 : Int) = (473936027961189553387243718051111768323277660 : Int) * 994719930012192426799689 * 1215768803348235188310731 := rfl
  have hBridge23 : ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH4) = N3.frac (473936027961189553387243718051111768323277660) (403116486325854481426718668971217167409475387553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (403116486325854481426718668971217167409475387553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2821815404280981369987030682798520171866327712871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 403116486325854481426718668971217167409475387553 + (473936027961189553387243718051111768323277660 : Int) * 7) * (2821815404280981369987030682798520171866327712871 : Int) = (406434038521582808300429374997574949787738331173 : Int) * 7 * 403116486325854481426718668971217167409475387553 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH4)) = N3.frac (406434038521582808300429374997574949787738331173) (2821815404280981369987030682798520171866327712871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2821815404280981369987030682798520171866327712871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2821815404280981369987030682798520171866327712871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (406434038521582808300429374997574949787738331173 : Int) * 2821815404280981369987030682798520171866327712871 = (406434038521582808300429374997574949787738331173 : Int) * 2821815404280981369987030682798520171866327712871 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH4)) = q11EdgeS003G009082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 3 2 q11EdgeS003G009082P07LogH4 q11EdgeS003G009082P07LogH3 q11EdgeS003G009082P07LogH4_exact hBridge32
theorem q11EdgeS003G009082P07LogH2_exact : hsum (q11EdgeS003G009082P07LogY ^ 2) 2 4 = q11EdgeS003G009082P07LogH2 := by
  have hBridge1 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt2 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge6 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge8 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P07LogH2 = N3.frac (2828123091322853200559102953348520170085563509443212814774951188774825504) (14034580107268521332218669745480976964028852408527772496402703287120485595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P07LogH3 = N3.frac (406434038521582808300429374997574949787738331173) (2821815404280981369987030682798520171866327712871) := rfl
  have hInt19 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2821815404280981369987030682798520171866327712871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2806916021453704266443733949096195392805770481705554499280540657424097119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10435676079833445413449 : Int) * (406434038521582808300429374997574949787738331173 : Int) * (2806916021453704266443733949096195392805770481705554499280540657424097119 : Int) = (4241413973829786823073800850464955455958605547531663098882106270145677 : Int) * 994719930012192426799689 * 2821815404280981369987030682798520171866327712871 := rfl
  have hBridge23 : ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH3) = N3.frac (4241413973829786823073800850464955455958605547531663098882106270145677) (2806916021453704266443733949096195392805770481705554499280540657424097119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2806916021453704266443733949096195392805770481705554499280540657424097119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14034580107268521332218669745480976964028852408527772496402703287120485595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2806916021453704266443733949096195392805770481705554499280540657424097119 + (4241413973829786823073800850464955455958605547531663098882106270145677 : Int) * 5) * (14034580107268521332218669745480976964028852408527772496402703287120485595 : Int) = (2828123091322853200559102953348520170085563509443212814774951188774825504 : Int) * 5 * 2806916021453704266443733949096195392805770481705554499280540657424097119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH3)) = N3.frac (2828123091322853200559102953348520170085563509443212814774951188774825504) (14034580107268521332218669745480976964028852408527772496402703287120485595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14034580107268521332218669745480976964028852408527772496402703287120485595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14034580107268521332218669745480976964028852408527772496402703287120485595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2828123091322853200559102953348520170085563509443212814774951188774825504 : Int) * 14034580107268521332218669745480976964028852408527772496402703287120485595 = (2828123091322853200559102953348520170085563509443212814774951188774825504 : Int) * 14034580107268521332218669745480976964028852408527772496402703287120485595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH3)) = q11EdgeS003G009082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 2 3 q11EdgeS003G009082P07LogH3 q11EdgeS003G009082P07LogH2 q11EdgeS003G009082P07LogH3_exact hBridge32
theorem q11EdgeS003G009082P07LogH1_exact : hsum (q11EdgeS003G009082P07LogY ^ 2) 1 5 = q11EdgeS003G009082P07LogH1 := by
  have hBridge1 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt2 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge6 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge8 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P07LogH1 = N3.frac (4683005557179159724967003710750009494141666381493094669167816546611170536921696818197676601463281) (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P07LogH2 = N3.frac (2828123091322853200559102953348520170085563509443212814774951188774825504) (14034580107268521332218669745480976964028852408527772496402703287120485595) := rfl
  have hInt19 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14034580107268521332218669745480976964028852408527772496402703287120485595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10435676079833445413449 : Int) * (2828123091322853200559102953348520170085563509443212814774951188774825504 : Int) * (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 : Int) = (29513376494942517830235459486039719367925040850881104860887261809287064078909147305944109803296 : Int) * 994719930012192426799689 * 14034580107268521332218669745480976964028852408527772496402703287120485595 := rfl
  have hBridge23 : ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH2) = N3.frac (29513376494942517830235459486039719367925040850881104860887261809287064078909147305944109803296) (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 + (29513376494942517830235459486039719367925040850881104860887261809287064078909147305944109803296 : Int) * 3) * (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 : Int) = (4683005557179159724967003710750009494141666381493094669167816546611170536921696818197676601463281 : Int) * 3 * 13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH2)) = N3.frac (4683005557179159724967003710750009494141666381493094669167816546611170536921696818197676601463281) (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4683005557179159724967003710750009494141666381493094669167816546611170536921696818197676601463281 : Int) * 13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 = (4683005557179159724967003710750009494141666381493094669167816546611170536921696818197676601463281 : Int) * 13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH2)) = q11EdgeS003G009082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 1 4 q11EdgeS003G009082P07LogH2 q11EdgeS003G009082P07LogH1 q11EdgeS003G009082P07LogH2_exact hBridge32
theorem q11EdgeS003G009082P07LogH0_exact : hsum (q11EdgeS003G009082P07LogY ^ 2) 0 6 = q11EdgeS003G009082P07LogH0 := by
  have hBridge1 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt2 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge6 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge8 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P07LogH0 = N3.frac (13935634577922249418853342743481642999239822366059052747794614189047371224401473812384180274051594853786118902821512300164) (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P07LogH1 = N3.frac (4683005557179159724967003710750009494141666381493094669167816546611170536921696818197676601463281) (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955) := rfl
  have hInt19 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10435676079833445413449 : Int) * (4683005557179159724967003710750009494141666381493094669167816546611170536921696818197676601463281 : Int) * (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 : Int) = (48870329074781653361945529075719642762625837363271552823418338020613649620798268189742456527649768290672956431437066169 : Int) * 994719930012192426799689 * 13960476542052651621410304753791909324321224021926640692920787854405650418528363012675197474979955 := rfl
  have hBridge23 : ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH1) = N3.frac (48870329074781653361945529075719642762625837363271552823418338020613649620798268189742456527649768290672956431437066169) (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 + (48870329074781653361945529075719642762625837363271552823418338020613649620798268189742456527649768290672956431437066169 : Int) * 1) * (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 : Int) = (13935634577922249418853342743481642999239822366059052747794614189047371224401473812384180274051594853786118902821512300164 : Int) * 1 * 13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH1)) = N3.frac (13935634577922249418853342743481642999239822366059052747794614189047371224401473812384180274051594853786118902821512300164) (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13935634577922249418853342743481642999239822366059052747794614189047371224401473812384180274051594853786118902821512300164 : Int) * 13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 = (13935634577922249418853342743481642999239822366059052747794614189047371224401473812384180274051594853786118902821512300164 : Int) * 13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P07LogY ^ 2) * q11EdgeS003G009082P07LogH1)) = q11EdgeS003G009082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 0 5 q11EdgeS003G009082P07LogH1 q11EdgeS003G009082P07LogH0 q11EdgeS003G009082P07LogH1_exact hBridge32
theorem q11EdgeS003G009082P07LogP0_exact : (q11EdgeS003G009082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P07LogP0 := by
  have hBridge1 : q11EdgeS003G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082P07LogP1_exact : (q11EdgeS003G009082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P07LogP1 := by
  have hBridge1 : q11EdgeS003G009082P07LogP1 = N3.frac (10435676079833445413449) (994719930012192426799689) := rfl
  have hBridge2 : q11EdgeS003G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt4 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge8 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge10 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10435676079833445413449 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 1 * 994719930012192426799689 := rfl
  have hBridge15 : (q11EdgeS003G009082P07LogP0 * (q11EdgeS003G009082P07LogY ^ 2)) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10435676079833445413449 : Int) * 994719930012192426799689 = (10435676079833445413449 : Int) * 994719930012192426799689 := rfl
  have hBridge19 : (q11EdgeS003G009082P07LogP0 * (q11EdgeS003G009082P07LogY ^ 2)) = q11EdgeS003G009082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 0 q11EdgeS003G009082P07LogP0 q11EdgeS003G009082P07LogP1 q11EdgeS003G009082P07LogP0_exact hBridge19
theorem q11EdgeS003G009082P07LogP2_exact : (q11EdgeS003G009082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P07LogP2 := by
  have hBridge1 : q11EdgeS003G009082P07LogP2 = N3.frac (108903335243207946970258619630141174550075601) (989467739163460999865582187474805774550530496721) := rfl
  have hBridge2 : q11EdgeS003G009082P07LogP1 = N3.frac (10435676079833445413449) (994719930012192426799689) := rfl
  have hBridge3 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt4 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge8 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge10 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge9.trans hBridge8
  have hInt11 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (989467739163460999865582187474805774550530496721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10435676079833445413449 : Int) * (10435676079833445413449 : Int) * (989467739163460999865582187474805774550530496721 : Int) = (108903335243207946970258619630141174550075601 : Int) * 994719930012192426799689 * 994719930012192426799689 := rfl
  have hBridge15 : (q11EdgeS003G009082P07LogP1 * (q11EdgeS003G009082P07LogY ^ 2)) = N3.frac (108903335243207946970258619630141174550075601) (989467739163460999865582187474805774550530496721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (989467739163460999865582187474805774550530496721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (989467739163460999865582187474805774550530496721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108903335243207946970258619630141174550075601 : Int) * 989467739163460999865582187474805774550530496721 = (108903335243207946970258619630141174550075601 : Int) * 989467739163460999865582187474805774550530496721 := rfl
  have hBridge19 : (q11EdgeS003G009082P07LogP1 * (q11EdgeS003G009082P07LogY ^ 2)) = q11EdgeS003G009082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 1 q11EdgeS003G009082P07LogP1 q11EdgeS003G009082P07LogP2 q11EdgeS003G009082P07LogP1_exact hBridge19
theorem q11EdgeS003G009082P07LogP3_exact : (q11EdgeS003G009082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P07LogP3 := by
  have hBridge1 : q11EdgeS003G009082P07LogP3 = N3.frac (1136479930611627804687978901649533744789286575682374714829652157849) (984243280250000197324426189942821761113711727351298330916553217538319769) := rfl
  have hBridge2 : q11EdgeS003G009082P07LogP2 = N3.frac (108903335243207946970258619630141174550075601) (989467739163460999865582187474805774550530496721) := rfl
  have hBridge3 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt4 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge8 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge10 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge9.trans hBridge8
  have hInt11 : (989467739163460999865582187474805774550530496721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (984243280250000197324426189942821761113711727351298330916553217538319769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108903335243207946970258619630141174550075601 : Int) * (10435676079833445413449 : Int) * (984243280250000197324426189942821761113711727351298330916553217538319769 : Int) = (1136479930611627804687978901649533744789286575682374714829652157849 : Int) * 989467739163460999865582187474805774550530496721 * 994719930012192426799689 := rfl
  have hBridge15 : (q11EdgeS003G009082P07LogP2 * (q11EdgeS003G009082P07LogY ^ 2)) = N3.frac (1136479930611627804687978901649533744789286575682374714829652157849) (984243280250000197324426189942821761113711727351298330916553217538319769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (984243280250000197324426189942821761113711727351298330916553217538319769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984243280250000197324426189942821761113711727351298330916553217538319769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1136479930611627804687978901649533744789286575682374714829652157849 : Int) * 984243280250000197324426189942821761113711727351298330916553217538319769 = (1136479930611627804687978901649533744789286575682374714829652157849 : Int) * 984243280250000197324426189942821761113711727351298330916553217538319769 := rfl
  have hBridge19 : (q11EdgeS003G009082P07LogP2 * (q11EdgeS003G009082P07LogY ^ 2)) = q11EdgeS003G009082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 2 q11EdgeS003G009082P07LogP2 q11EdgeS003G009082P07LogP3 q11EdgeS003G009082P07LogP2_exact hBridge19
theorem q11EdgeS003G009082P07LogP4_exact : (q11EdgeS003G009082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P07LogP4 := by
  have hBridge1 : q11EdgeS003G009082P07LogP4 = N3.frac (11859936427094538106278724449925809738126333373348365112917589807058884308374314815511201) (979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841) := rfl
  have hBridge2 : q11EdgeS003G009082P07LogP3 = N3.frac (1136479930611627804687978901649533744789286575682374714829652157849) (984243280250000197324426189942821761113711727351298330916553217538319769) := rfl
  have hBridge3 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt4 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge8 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge10 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge9.trans hBridge8
  have hInt11 : (984243280250000197324426189942821761113711727351298330916553217538319769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1136479930611627804687978901649533744789286575682374714829652157849 : Int) * (10435676079833445413449 : Int) * (979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841 : Int) = (11859936427094538106278724449925809738126333373348365112917589807058884308374314815511201 : Int) * 984243280250000197324426189942821761113711727351298330916553217538319769 * 994719930012192426799689 := rfl
  have hBridge15 : (q11EdgeS003G009082P07LogP3 * (q11EdgeS003G009082P07LogY ^ 2)) = N3.frac (11859936427094538106278724449925809738126333373348365112917589807058884308374314815511201) (979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11859936427094538106278724449925809738126333373348365112917589807058884308374314815511201 : Int) * 979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841 = (11859936427094538106278724449925809738126333373348365112917589807058884308374314815511201 : Int) * 979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841 := rfl
  have hBridge19 : (q11EdgeS003G009082P07LogP3 * (q11EdgeS003G009082P07LogY ^ 2)) = q11EdgeS003G009082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 3 q11EdgeS003G009082P07LogP3 q11EdgeS003G009082P07LogP4 q11EdgeS003G009082P07LogP3_exact hBridge19
theorem q11EdgeS003G009082P07LogP5_exact : (q11EdgeS003G009082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P07LogP5 := by
  have hBridge1 : q11EdgeS003G009082P07LogP5 = N3.frac (123766454880575808406205507606520363010870993058799722279576960886902432528739076469327227656726698075735542249) (973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449) := rfl
  have hBridge2 : q11EdgeS003G009082P07LogP4 = N3.frac (11859936427094538106278724449925809738126333373348365112917589807058884308374314815511201) (979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841) := rfl
  have hBridge3 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt4 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge8 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge10 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge9.trans hBridge8
  have hInt11 : (979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11859936427094538106278724449925809738126333373348365112917589807058884308374314815511201 : Int) * (10435676079833445413449 : Int) * (973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449 : Int) = (123766454880575808406205507606520363010870993058799722279576960886902432528739076469327227656726698075735542249 : Int) * 979046406845250892930073320395796238329020905433816360282756550828448211169521561927870991751841 * 994719930012192426799689 := rfl
  have hBridge15 : (q11EdgeS003G009082P07LogP4 * (q11EdgeS003G009082P07LogY ^ 2)) = N3.frac (123766454880575808406205507606520363010870993058799722279576960886902432528739076469327227656726698075735542249) (973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123766454880575808406205507606520363010870993058799722279576960886902432528739076469327227656726698075735542249 : Int) * 973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449 = (123766454880575808406205507606520363010870993058799722279576960886902432528739076469327227656726698075735542249 : Int) * 973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449 := rfl
  have hBridge19 : (q11EdgeS003G009082P07LogP4 * (q11EdgeS003G009082P07LogY ^ 2)) = q11EdgeS003G009082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 4 q11EdgeS003G009082P07LogP4 q11EdgeS003G009082P07LogP5 q11EdgeS003G009082P07LogP4_exact hBridge19
theorem q11EdgeS003G009082P07LogP6_exact : (q11EdgeS003G009082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P07LogP6 := by
  have hBridge1 : q11EdgeS003G009082P07LogP6 = N3.frac (1291586632683010349689784439443714455723320117576524243536317184669954736482273159951348693043310884970842258901711163395502012306801) (968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361) := rfl
  have hBridge2 : q11EdgeS003G009082P07LogP5 = N3.frac (123766454880575808406205507606520363010870993058799722279576960886902432528739076469327227656726698075735542249) (973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449) := rfl
  have hBridge3 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hInt4 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge8 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge10 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge9.trans hBridge8
  have hInt11 : (973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123766454880575808406205507606520363010870993058799722279576960886902432528739076469327227656726698075735542249 : Int) * (10435676079833445413449 : Int) * (968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361 : Int) = (1291586632683010349689784439443714455723320117576524243536317184669954736482273159951348693043310884970842258901711163395502012306801 : Int) * 973876973295796440696799285166129689934764431882561278608369579162915466283320103099350184605575369632148157279303977449 * 994719930012192426799689 := rfl
  have hBridge15 : (q11EdgeS003G009082P07LogP5 * (q11EdgeS003G009082P07LogY ^ 2)) = N3.frac (1291586632683010349689784439443714455723320117576524243536317184669954736482273159951348693043310884970842258901711163395502012306801) (968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1291586632683010349689784439443714455723320117576524243536317184669954736482273159951348693043310884970842258901711163395502012306801 : Int) * 968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361 = (1291586632683010349689784439443714455723320117576524243536317184669954736482273159951348693043310884970842258901711163395502012306801 : Int) * 968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361 := rfl
  have hBridge19 : (q11EdgeS003G009082P07LogP5 * (q11EdgeS003G009082P07LogY ^ 2)) = q11EdgeS003G009082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07LogY ^ 2) 5 q11EdgeS003G009082P07LogP5 q11EdgeS003G009082P07LogP6 q11EdgeS003G009082P07LogP5_exact hBridge19
def q11EdgeS003G009082P07LogPositive : QI := ⟨((268046872055 : Rat) / 549755813888), ((536093744113 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P07LogPositive_exact : logPos q11EdgeS003G009082P07LogArgument q11EdgeS003G009082P07LogK = q11EdgeS003G009082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082P07LogArgument q11EdgeS003G009082P07LogK q11EdgeS003G009082P07LogDown q11EdgeS003G009082P07LogUp q11EdgeS003G009082P07LogY q11EdgeS003G009082P07LogH0 q11EdgeS003G009082P07LogP6 q11EdgeS003G009082P07LogPositive
    q11EdgeS003G009082P07LogDown_exact q11EdgeS003G009082P07LogUp_exact q11EdgeS003G009082P07LogY_exact q11EdgeS003G009082P07LogH0_exact q11EdgeS003G009082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P07LogDown = N3.frac (447600656995) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G009082P07LogUp = N3.frac (895201313991) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082P07LogY = N3.frac (-102155156893) (997356470883) := rfl
  have hBridge7 : q11EdgeS003G009082P07LogH0 = N3.frac (13935634577922249418853342743481642999239822366059052747794614189047371224401473812384180274051594853786118902821512300164) (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995) := rfl
  have hBridge8 : q11EdgeS003G009082P07LogP6 = N3.frac (1291586632683010349689784439443714455723320117576524243536317184669954736482273159951348693043310884970842258901711163395502012306801) (968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (447600656995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447600656994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (997356470883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997356470882 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102155156893 : Int) * 1 < (0 : Int) * 997356470883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102155156892 rfl
  have hBridge16 : q11EdgeS003G009082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082P07LogY) = N3.frac (102155156893) (997356470883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102155156893) (997356470883))
  have hInt18 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102155156893 : Int) * (13935634577922249418853342743481642999239822366059052747794614189047371224401473812384180274051594853786118902821512300164 : Int) * (13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 : Int) = (-1423596936711163223338441300117870293652759133538213011553921572222538169637946067324536782286936409065392371583284609398782729630452 : Int) * 997356470883 * 13886764248847467765491397214405923356477196528695781194971195851026757574780675544194437817523945085495445946390075233995 := rfl
  have hBridge22 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0) = N3.frac (-1423596936711163223338441300117870293652759133538213011553921572222538169637946067324536782286936409065392371583284609398782729630452) (13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1423596936711163223338441300117870293652759133538213011553921572222538169637946067324536782286936409065392371583284609398782729630452 : Int) * (13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 : Int) = (-2847193873422326446676882600235740587305518267076426023107843144445076339275892134649073564573872818130784743166569218797565459260904 : Int) * 1 * 13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) = N3.frac (-2847193873422326446676882600235740587305518267076426023107843144445076339275892134649073564573872818130784743166569218797565459260904) (13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (966173955975053115217205581537978706957219543308153753904150846550692714943049171779156565057876148169868823229395900613196064262393014059130165185552067763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102155156893 : Int) * (1291586632683010349689784439443714455723320117576524243536317184669954736482273159951348693043310884970842258901711163395502012306801 : Int) * (966173955975053115217205581537978706957219543308153753904150846550692714943049171779156565057876148169868823229395900613196064262393014059130165185552067763 : Int) = (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293 : Int) * 997356470883 * 968734834717280428492981013276703837128454237754860769055429888046696206620904982280705980384338176991520607417208818291218061393081919696213361 := rfl
  have hBridge32 : ((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) = N3.frac (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293) (966173955975053115217205581537978706957219543308153753904150846550692714943049171779156565057876148169868823229395900613196064262393014059130165185552067763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (997356470883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102155156893 : Int) * (-102155156893 : Int) * (994719930012192426799689 : Int) = (10435676079833445413449 : Int) * 997356470883 * 997356470883 := rfl
  have hBridge37 : (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) = N3.frac (10435676079833445413449) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082P07LogY ^ 2) = (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogY) := pow_two q11EdgeS003G009082P07LogY
  have hBridge39 : (q11EdgeS003G009082P07LogY ^ 2) = N3.frac (10435676079833445413449) (994719930012192426799689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 994719930012192426799689 - (10435676079833445413449 : Int) * 1) * (994719930012192426799689 : Int) = (984284253932358981386240 : Int) * 1 * 994719930012192426799689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2)) = N3.frac (984284253932358981386240) (994719930012192426799689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (966173955975053115217205581537978706957219543308153753904150846550692714943049171779156565057876148169868823229395900613196064262393014059130165185552067763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (994719930012192426799689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (956037757697409950560898143081311734190243965986516091376419800523649971775426678859595235998748558016005130643489671603371361382613612103198065786177454080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (984284253932358981386240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293 : Int) * 994719930012192426799689 * (956037757697409950560898143081311734190243965986516091376419800523649971775426678859595235998748558016005130643489671603371361382613612103198065786177454080 : Int) = (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293 : Int) * 966173955975053115217205581537978706957219543308153753904150846550692714943049171779156565057876148169868823229395900613196064262393014059130165185552067763 * (984284253932358981386240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))) = N3.frac (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293) (956037757697409950560898143081311734190243965986516091376419800523649971775426678859595235998748558016005130643489671603371361382613612103198065786177454080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (956037757697409950560898143081311734190243965986516091376419800523649971775426678859595235998748558016005130643489671603371361382613612103198065786177454080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (478018878848704975280449071540655867095121982993258045688209900261824985887713339429797617999374279008002565321744835801685680691306806051599032893088727040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293 : Int) * (478018878848704975280449071540655867095121982993258045688209900261824985887713339429797617999374279008002565321744835801685680691306806051599032893088727040 : Int) = (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293 : Int) * 1 * 956037757697409950560898143081311734190243965986516091376419800523649971775426678859595235998748558016005130643489671603371361382613612103198065786177454080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2)))) = N3.frac (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293) (478018878848704975280449071540655867095121982993258045688209900261824985887713339429797617999374279008002565321744835801685680691306806051599032893088727040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G009082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G009082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G009082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G009082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((895201313991 : Int) * 549755813888 - (447600656995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G009082P07LogUp - q11EdgeS003G009082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (895201313990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (447600656995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (895201313990 : Int) = (1 : Int) * 1099511627776 * (447600656995 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082P07LogUp - q11EdgeS003G009082P07LogDown) / q11EdgeS003G009082P07LogDown) = N3.frac (1) (895201313990) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (478018878848704975280449071540655867095121982993258045688209900261824985887713339429797617999374279008002565321744835801685680691306806051599032893088727040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2847193873422326446676882600235740587305518267076426023107843144445076339275892134649073564573872818130784743166569218797565459260904 : Int) * 478018878848704975280449071540655867095121982993258045688209900261824985887713339429797617999374279008002565321744835801685680691306806051599032893088727040 - (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293 : Int) * 13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585) * (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 : Int) = (-7566609863266309935354147367503755342241070031325169284786308546468197372093949335502481331625040321605040700945613302885491996989978337898201086243596570153 : Int) * 13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 * 478018878848704975280449071540655867095121982993258045688209900261824985887713339429797617999374279008002565321744835801685680691306806051599032893088727040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))))) = N3.frac (-7566609863266309935354147367503755342241070031325169284786308546468197372093949335502481331625040321605040700945613302885491996989978337898201086243596570153) (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7566609863266309935354147367503755342241070031325169284786308546468197372093949335502481331625040321605040700945613302885491996989978337898201086243596570153 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080) * (3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 : Int) = (1711499488126845037470643923354652288540983814598344360487350618421998205634409215982306687080874608371684184584431262721120062116811084545741351583647934016402166941647911 : Int) * 36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))))) + ((q11EdgeS003G009082P07LogK : Rat) * L2.lo)) = N3.frac (1711499488126845037470643923354652288540983814598344360487350618421998205634409215982306687080874608371684184584431262721120062116811084545741351583647934016402166941647911) (3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (478018878848704975280449071540655867095121982993258045688209900261824985887713339429797617999374279008002565321744835801685680691306806051599032893088727040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2847193873422326446676882600235740587305518267076426023107843144445076339275892134649073564573872818130784743166569218797565459260904 : Int) * 478018878848704975280449071540655867095121982993258045688209900261824985887713339429797617999374279008002565321744835801685680691306806051599032893088727040 + (131942235102634483808102723290722707867107868409893041032070623143371280528555085568112909984789921098371066688458829762837066677698473005929293 : Int) * 13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585) * (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 : Int) = (-7566609863245990831148341656997307522854298734313634673051185018149258496129870158301083848447550933467383053096464158615469337206501429629835521400683459031 : Int) * 13850054183214724850761601778056628606227078689125642571347228440818258746785642523504430000843874603817229680659893449074113629267585 * 478018878848704975280449071540655867095121982993258045688209900261824985887713339429797617999374279008002565321744835801685680691306806051599032893088727040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))))) = N3.frac (-7566609863245990831148341656997307522854298734313634673051185018149258496129870158301083848447550933467383053096464158615469337206501429629835521400683459031) (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (895201313990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7566609863245990831148341656997307522854298734313634673051185018149258496129870158301083848447550933467383053096464158615469337206501429629835521400683459031 : Int) * 895201313990 + (1 : Int) * 36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080) * (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 : Int) = (-7566609863204874432974956662302886834754666757402438235218886624207987822057140601679721223076887053007910829524403003480150842904019896011068470080022868439 : Int) * 36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 * 895201313990 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))))) + ((q11EdgeS003G009082P07LogUp - q11EdgeS003G009082P07LogDown) / q11EdgeS003G009082P07LogDown)) = N3.frac (-7566609863204874432974956662302886834754666757402438235218886624207987822057140601679721223076887053007910829524403003480150842904019896011068470080022868439) (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7566609863204874432974956662302886834754666757402438235218886624207987822057140601679721223076887053007910829524403003480150842904019896011068470080022868439 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080) * (3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 : Int) = (1711499488132703983547609079802274472396326474780473414684065621907743675638948791191249160727182286187428993545075233104664731422205523694058918796401642453365546375543769 : Int) * 36807453671350283096594578508630501766324392690480869517992162320160523913353927136094416585951819483616197529774352356729797413230624065973125532767831982080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))))) + ((q11EdgeS003G009082P07LogUp - q11EdgeS003G009082P07LogDown) / q11EdgeS003G009082P07LogDown)) + ((q11EdgeS003G009082P07LogK : Rat) * L2.hi)) = N3.frac (1711499488132703983547609079802274472396326474780473414684065621907743675638948791191249160727182286187428993545075233104664731422205523694058918796401642453365546375543769) (3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (536093744110 : Int) * 3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 ≤ (1711499488126845037470643923354652288540983814598344360487350618421998205634409215982306687080874608371684184584431262721120062116811084545741351583647934016402166941647911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1999608721477246313349563137605994198584791502061316442347437737974403202391363450082351851496439964132654195950372654343309081006803066845967212014908057064990231479975936 rfl
  have hInt115 : (1711499488126845037470643923354652288540983814598344360487350618421998205634409215982306687080874608371684184584431262721120062116811084545741351583647934016402166941647911 : Int) * 1099511627776 < ((536093744110 : Int)+1) * 3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1510623600390723494904161772045809940201943335516586305568990095598034457192102806640519603310061375170953509144379882118501737973473428703532827349699942935009768520024063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))))) + ((q11EdgeS003G009082P07LogK : Rat) * L2.lo))) = N3.frac (536093744110) 1099511627776 := root129_rdn_cert (536093744110 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((536093744113 : Int)-1) * 3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 < (1711499488132703983547609079802274472396326474780473414684065621907743675638948791191249160727182286187428993545075233104664731422205523694058918796401642453365546375543769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1421123415877075240601682373738141532118058832038948541088097808339018330620345447032345869199576387665241383371601974201550488751477493618084404191802064929746450324127743 rfl
  have hInt119 : (1711499488132703983547609079802274472396326474780473414684065621907743675638948791191249160727182286187428993545075233104664731422205523694058918796401642453365546375543769 : Int) * 1099511627776 ≤ (536093744113 : Int) * 3510232321867969808253724909651804138786734837577902747916427833572437659583466256722871454806501339303607705094752536461810818980276495549500039364608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2089108905990894567652042535913662606668676005538954206828330025233419328963120809690525585606924951638366321723150562260260330228799001931415635172805935070253549675872256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))))) + ((q11EdgeS003G009082P07LogUp - q11EdgeS003G009082P07LogDown) / q11EdgeS003G009082P07LogDown)) + ((q11EdgeS003G009082P07LogK : Rat) * L2.hi))) = N3.frac (536093744113) 1099511627776 := root129_rup_cert (536093744113 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082P07LogPositive.lo = N3.frac (268046872055) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G009082P07LogPositive.hi = N3.frac (536093744113) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (536093744110 : Int) * 549755813888 = (268046872055 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))))) + ((q11EdgeS003G009082P07LogK : Rat) * L2.lo))) = q11EdgeS003G009082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (536093744113 : Int) * 1099511627776 = (536093744113 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082P07LogY * q11EdgeS003G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P07LogY) * q11EdgeS003G009082P07LogP6) / ((1 : Rat) - (q11EdgeS003G009082P07LogY ^ 2))))) + ((q11EdgeS003G009082P07LogUp - q11EdgeS003G009082P07LogDown) / q11EdgeS003G009082P07LogDown)) + ((q11EdgeS003G009082P07LogK : Rat) * L2.hi))) = q11EdgeS003G009082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082P07LogValue : QI := ⟨((268046872055 : Rat) / 549755813888), ((536093744113 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P07LogValue_exact : logI q11EdgeS003G009082P07LogArgument = q11EdgeS003G009082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082P07LogArgument q11EdgeS003G009082P07LogK q11EdgeS003G009082P07LogPositive q11EdgeS003G009082P07LogValue q11EdgeS003G009082P07LogK_exact q11EdgeS003G009082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P07LogArgument = N3.frac (649683839377049289859614862235060727584969) (398980053206794738247742973261962750390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (398980053206794738247742973261962750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398980053206794738247742973261962750390624 rfl
  have hInt7 : (0 : Int) * 398980053206794738247742973261962750390625 < (649683839377049289859614862235060727584969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649683839377049289859614862235060727584968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P07LogPositive.lo = N3.frac (268046872055) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G009082P07LogPositive.hi = N3.frac (536093744113) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G009082P07LogValue.lo = N3.frac (268046872055) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G009082P07LogValue.hi = N3.frac (536093744113) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (268046872055 : Int) * 549755813888 = (268046872055 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G009082P07LogPositive.lo = q11EdgeS003G009082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (536093744113 : Int) * 1099511627776 = (536093744113 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G009082P07LogPositive.hi = q11EdgeS003G009082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082P07AtanMagnitude : Rat := ((792396605019331825187 : Rat) / 147619306768750000000)
def q11EdgeS003G009082P07AtanReduced : Rat := ((147619306768750000000 : Rat) / 792396605019331825187)
def q11EdgeS003G009082P07AtanRatio : Rat := ((-201919377944331825187 : Rat) / 3317205726846077300748)
def q11EdgeS003G009082P07AtanDown : Rat := ((-33463812951 : Rat) / 549755813888)
def q11EdgeS003G009082P07AtanUp : Rat := ((-66927625901 : Rat) / 1099511627776)
def q11EdgeS003G009082P07AtanIndex : Nat := 1
theorem q11EdgeS003G009082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082P07AtanArgument = q11EdgeS003G009082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082P07AtanArgument = N3.frac (792396605019331825187) (147619306768750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (147619306768750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147619306768749999999 rfl
  have hInt5 : (0 : Int) * 147619306768750000000 ≤ (792396605019331825187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792396605019331825187 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082P07AtanMagnitude = N3.frac (792396605019331825187) (147619306768750000000) := rfl
  have hInt8 : (147619306768750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (147619306768750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (792396605019331825187 : Int) * 147619306768750000000 = (792396605019331825187 : Int) * 147619306768750000000 := rfl
  have hBridge11 : q11EdgeS003G009082P07AtanArgument = q11EdgeS003G009082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082P07AtanMagnitude = q11EdgeS003G009082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G009082P07AtanMagnitude = N3.frac (792396605019331825187) (147619306768750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (147619306768750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147619306768749999999 rfl
  have hInt5 : (1 : Int) * 147619306768750000000 < (792396605019331825187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644777298250581825186 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (147619306768750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 147619306768750000000 * (792396605019331825187 : Int) = (147619306768750000000 : Int) * 1 * (792396605019331825187 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082P07AtanMagnitude) = N3.frac (147619306768750000000) (792396605019331825187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082P07AtanReduced = N3.frac (147619306768750000000) (792396605019331825187) := rfl
  have hInt14 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (147619306768750000000 : Int) * 792396605019331825187 = (147619306768750000000 : Int) * 792396605019331825187 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082P07AtanMagnitude) = q11EdgeS003G009082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082P07AtanIndex_exact : atIdx q11EdgeS003G009082P07AtanReduced = q11EdgeS003G009082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G009082P07AtanReduced = N3.frac (147619306768750000000) (792396605019331825187) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (792396605019331825187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792396605019331825186 rfl
  have hInt12 : (1 : Int) * 792396605019331825187 ≤ (147619306768750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388557849130668174813 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G009082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (792396605019331825187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792396605019331825186 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (147619306768750000000 : Int) * 8 < (3 : Int) * 792396605019331825187 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196235360907995475560 rfl
  have hBridge25 : q11EdgeS003G009082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G009082P07AtanIndex]
theorem q11EdgeS003G009082P07AtanRatio_exact : (q11EdgeS003G009082P07AtanReduced - (q11EdgeS003G009082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082P07AtanReduced * ((q11EdgeS003G009082P07AtanIndex : Rat) / 4)) = q11EdgeS003G009082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G009082P07AtanReduced = N3.frac (147619306768750000000) (792396605019331825187) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G009082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G009082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G009082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3169586420077327300748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((147619306768750000000 : Int) * 4 - (1 : Int) * 792396605019331825187) * (3169586420077327300748 : Int) = (-201919377944331825187 : Int) * 792396605019331825187 * 4 := rfl
  have hBridge16 : (q11EdgeS003G009082P07AtanReduced - ((q11EdgeS003G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-201919377944331825187) (3169586420077327300748) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147619306768750000000 : Int) * (1 : Int) * (792396605019331825187 : Int) = (36904826692187500000 : Int) * 792396605019331825187 * 4 := rfl
  have hBridge22 : (q11EdgeS003G009082P07AtanReduced * ((q11EdgeS003G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (36904826692187500000) (792396605019331825187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 792396605019331825187 + (36904826692187500000 : Int) * 1) * (792396605019331825187 : Int) = (829301431711519325187 : Int) * 1 * 792396605019331825187 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082P07AtanReduced * ((q11EdgeS003G009082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (829301431711519325187) (792396605019331825187) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3169586420077327300748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (792396605019331825187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3317205726846077300748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (829301431711519325187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-201919377944331825187 : Int) * 792396605019331825187 * (3317205726846077300748 : Int) = (-201919377944331825187 : Int) * 3169586420077327300748 * (829301431711519325187 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P07AtanReduced - ((q11EdgeS003G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P07AtanReduced * ((q11EdgeS003G009082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-201919377944331825187) (3317205726846077300748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082P07AtanRatio = N3.frac (-201919377944331825187) (3317205726846077300748) := rfl
  have hInt35 : (3317205726846077300748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3317205726846077300748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-201919377944331825187 : Int) * 3317205726846077300748 = (-201919377944331825187 : Int) * 3317205726846077300748 := rfl
  have hBridge38 : ((q11EdgeS003G009082P07AtanReduced - ((q11EdgeS003G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P07AtanReduced * ((q11EdgeS003G009082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082P07AtanDown_exact : rdn q11EdgeS003G009082P07AtanRatio = q11EdgeS003G009082P07AtanDown := by
  have hBridge1 : q11EdgeS003G009082P07AtanRatio = N3.frac (-201919377944331825187) (3317205726846077300748) := rfl
  have hInt2 : 0 < (3317205726846077300748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-66927625902 : Int) * 3317205726846077300748 ≤ (-201919377944331825187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3236622096596643180584 rfl
  have hInt4 : (-201919377944331825187 : Int) * 1099511627776 < ((-66927625902 : Int)+1) * 3317205726846077300748 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80583630249434120163 rfl
  have hBridge5 : (rdn q11EdgeS003G009082P07AtanRatio) = N3.frac (-66927625902) 1099511627776 := root129_rdn_cert (-66927625902 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66927625902 : Int) * 549755813888 = (-33463812951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082P07AtanRatio) = q11EdgeS003G009082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082P07AtanUp_exact : rup q11EdgeS003G009082P07AtanRatio = q11EdgeS003G009082P07AtanUp := by
  have hBridge1 : q11EdgeS003G009082P07AtanRatio = N3.frac (-201919377944331825187) (3317205726846077300748) := rfl
  have hInt2 : 0 < (3317205726846077300748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-66927625901 : Int)-1) * 3317205726846077300748 < (-201919377944331825187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3236622096596643180583 rfl
  have hInt4 : (-201919377944331825187 : Int) * 1099511627776 ≤ (-66927625901 : Int) * 3317205726846077300748 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80583630249434120164 rfl
  have hBridge5 : (rup q11EdgeS003G009082P07AtanRatio) = N3.frac (-66927625901) 1099511627776 := root129_rup_cert (-66927625901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P07AtanUp = N3.frac (-66927625901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66927625901 : Int) * 1099511627776 = (-66927625901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082P07AtanRatio) = q11EdgeS003G009082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082P07AtanH0 : Rat := ((969669009106666523625760253384999795897964406686971533233262611934240394905967624135410716443724179257661826659790657133 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G009082P07AtanH1 : Rat := ((3205201724495592754737085982346783175530798201701362960187437732601857357429577206396539446410921 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G009082P07AtanH2 : Rat := ((2120128127472052759680067283834174773268375332163645352292857406785092813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G009082P07AtanH3 : Rat := ((1001895552697831174199131101599864239874931261671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G009082P07AtanH4 : Rat := ((3314467562945254592486375 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G009082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P07AtanP1 : Rat := ((1119826777219515328401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G009082P07AtanP2 : Rat := ((1254012010977846014458963766556998877216801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G009082P07AtanP3 : Rat := ((1404276228847884779182477078462872865020228503697611348389665201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G009082P07AtanP4 : Rat := ((1572546123676701393080531258827905858779791106350055904363064920085908956111956673601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G009082P07AtanP5 : Rat := ((1760979257705921889769392088875493623817944312290405111005322865612533234105828018595752079305207082242001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G009082P07AtanP6 : Rat := ((1971991726907236863696872269649924205591734375631023444630576312866949530458085489886644567949472098776895042428440864870370401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G009082P07AtanH6_exact : hsum (-q11EdgeS003G009082P07AtanDown ^ 2) 6 0 = q11EdgeS003G009082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge8 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (-1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082P07AtanH5_exact : hsum (-q11EdgeS003G009082P07AtanDown ^ 2) 5 1 = q11EdgeS003G009082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge8 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (-1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1119826777219515328401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH6)) = q11EdgeS003G009082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P07AtanDown ^ 2) 5 0 q11EdgeS003G009082P07AtanH6 q11EdgeS003G009082P07AtanH5 q11EdgeS003G009082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4fb7a4bef22d1d4f : q11EdgeS003G009082P07AtanH4 = N3.frac (3314467562945254592486375) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanH4_exact : hsum (-q11EdgeS003G009082P07AtanDown ^ 2) 4 2 = q11EdgeS003G009082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge8 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (-1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P07AtanH4 = N3.frac (3314467562945254592486375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fb7a4bef22d1d4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1119826777219515328401 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1119826777219515328401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH5) = N3.frac (-1119826777219515328401) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1119826777219515328401 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314467562945254592486375 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH5)) = N3.frac (3314467562945254592486375) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314467562945254592486375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314467562945254592486375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH5)) = q11EdgeS003G009082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P07AtanDown ^ 2) 4 1 q11EdgeS003G009082P07AtanH5 q11EdgeS003G009082P07AtanH4 q11EdgeS003G009082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2bb95e4a37f6547b : q11EdgeS003G009082P07AtanH3 = N3.frac (1001895552697831174199131101599864239874931261671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanH3_exact : hsum (-q11EdgeS003G009082P07AtanDown ^ 2) 3 3 = q11EdgeS003G009082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge8 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (-1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P07AtanH3 = N3.frac (1001895552697831174199131101599864239874931261671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2bb95e4a37f6547b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P07AtanH4 = N3.frac (3314467562945254592486375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fb7a4bef22d1d4f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1119826777219515328401 : Int) * (3314467562945254592486375 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-412403281023511723700317270368619448360337375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH4) = N3.frac (-412403281023511723700317270368619448360337375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-412403281023511723700317270368619448360337375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001895552697831174199131101599864239874931261671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH4)) = N3.frac (1001895552697831174199131101599864239874931261671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001895552697831174199131101599864239874931261671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001895552697831174199131101599864239874931261671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH4)) = q11EdgeS003G009082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P07AtanDown ^ 2) 3 2 q11EdgeS003G009082P07AtanH4 q11EdgeS003G009082P07AtanH3 q11EdgeS003G009082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af1076cdcbdb7bc0 : q11EdgeS003G009082P07AtanH2 = N3.frac (2120128127472052759680067283834174773268375332163645352292857406785092813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanH2_exact : hsum (-q11EdgeS003G009082P07AtanDown ^ 2) 2 4 = q11EdgeS003G009082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge8 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (-1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P07AtanH2 = N3.frac (2120128127472052759680067283834174773268375332163645352292857406785092813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af1076cdcbdb7bc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P07AtanH3 = N3.frac (1001895552697831174199131101599864239874931261671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2bb95e4a37f6547b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1119826777219515328401 : Int) * (1001895552697831174199131101599864239874931261671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1121949467888177369967504349429813217313246252966741339440010829018071 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH3) = N3.frac (-1121949467888177369967504349429813217313246252966741339440010829018071) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1121949467888177369967504349429813217313246252966741339440010829018071 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120128127472052759680067283834174773268375332163645352292857406785092813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH3)) = N3.frac (2120128127472052759680067283834174773268375332163645352292857406785092813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120128127472052759680067283834174773268375332163645352292857406785092813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120128127472052759680067283834174773268375332163645352292857406785092813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH3)) = q11EdgeS003G009082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P07AtanDown ^ 2) 2 3 q11EdgeS003G009082P07AtanH3 q11EdgeS003G009082P07AtanH2 q11EdgeS003G009082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b1ceb8bf09d9d632 : q11EdgeS003G009082P07AtanH1 = N3.frac (3205201724495592754737085982346783175530798201701362960187437732601857357429577206396539446410921) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanH1_exact : hsum (-q11EdgeS003G009082P07AtanDown ^ 2) 1 5 = q11EdgeS003G009082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge8 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (-1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P07AtanH1 = N3.frac (3205201724495592754737085982346783175530798201701362960187437732601857357429577206396539446410921) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1ceb8bf09d9d632
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P07AtanH2 = N3.frac (2120128127472052759680067283834174773268375332163645352292857406785092813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af1076cdcbdb7bc0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1119826777219515328401 : Int) * (2120128127472052759680067283834174773268375332163645352292857406785092813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2374176248279474621600710149089936440308465458023956538576770137342592348404748595476959882013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH2) = N3.frac (-2374176248279474621600710149089936440308465458023956538576770137342592348404748595476959882013) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2374176248279474621600710149089936440308465458023956538576770137342592348404748595476959882013 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3205201724495592754737085982346783175530798201701362960187437732601857357429577206396539446410921 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH2)) = N3.frac (3205201724495592754737085982346783175530798201701362960187437732601857357429577206396539446410921) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3205201724495592754737085982346783175530798201701362960187437732601857357429577206396539446410921 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3205201724495592754737085982346783175530798201701362960187437732601857357429577206396539446410921 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH2)) = q11EdgeS003G009082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P07AtanDown ^ 2) 1 4 q11EdgeS003G009082P07AtanH2 q11EdgeS003G009082P07AtanH1 q11EdgeS003G009082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f545989703c6e00 : q11EdgeS003G009082P07AtanH0 = N3.frac (969669009106666523625760253384999795897964406686971533233262611934240394905967624135410716443724179257661826659790657133) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanH0_exact : hsum (-q11EdgeS003G009082P07AtanDown ^ 2) 0 6 = q11EdgeS003G009082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge8 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (-1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P07AtanH0 = N3.frac (969669009106666523625760253384999795897964406686971533233262611934240394905967624135410716443724179257661826659790657133) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f545989703c6e00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P07AtanH1 = N3.frac (3205201724495592754737085982346783175530798201701362960187437732601857357429577206396539446410921) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1ceb8bf09d9d632
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1119826777219515328401 : Int) * (3205201724495592754737085982346783175530798201701362960187437732601857357429577206396539446410921 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1196423572493444164795294682538848259200368937297072664983337546374189543723645329836804076640142131813487021369289107 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH1) = N3.frac (-1196423572493444164795294682538848259200368937297072664983337546374189543723645329836804076640142131813487021369289107) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1196423572493444164795294682538848259200368937297072664983337546374189543723645329836804076640142131813487021369289107 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969669009106666523625760253384999795897964406686971533233262611934240394905967624135410716443724179257661826659790657133 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH1)) = N3.frac (969669009106666523625760253384999795897964406686971533233262611934240394905967624135410716443724179257661826659790657133) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969669009106666523625760253384999795897964406686971533233262611934240394905967624135410716443724179257661826659790657133 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969669009106666523625760253384999795897964406686971533233262611934240394905967624135410716443724179257661826659790657133 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P07AtanDown ^ 2)) * q11EdgeS003G009082P07AtanH1)) = q11EdgeS003G009082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P07AtanDown ^ 2) 0 5 q11EdgeS003G009082P07AtanH1 q11EdgeS003G009082P07AtanH0 q11EdgeS003G009082P07AtanH1_exact hBridge33
theorem q11EdgeS003G009082P07AtanP0_exact : (q11EdgeS003G009082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3b5b98f5b1fbeef : q11EdgeS003G009082P07AtanP1 = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanP1_exact : (q11EdgeS003G009082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G009082P07AtanP1 = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a3b5b98f5b1fbeef
  have hBridge2 : q11EdgeS003G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge10 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1119826777219515328401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P07AtanP0 * (q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1119826777219515328401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1119826777219515328401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P07AtanP0 * (q11EdgeS003G009082P07AtanDown ^ 2)) = q11EdgeS003G009082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07AtanDown ^ 2) 0 q11EdgeS003G009082P07AtanP0 q11EdgeS003G009082P07AtanP1 q11EdgeS003G009082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b867cce461b4ea5b : q11EdgeS003G009082P07AtanP2 = N3.frac (1254012010977846014458963766556998877216801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanP2_exact : (q11EdgeS003G009082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G009082P07AtanP2 = N3.frac (1254012010977846014458963766556998877216801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b867cce461b4ea5b
  have hBridge2 : q11EdgeS003G009082P07AtanP1 = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a3b5b98f5b1fbeef
  have hBridge3 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge10 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1119826777219515328401 : Int) * (1119826777219515328401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1254012010977846014458963766556998877216801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P07AtanP1 * (q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (1254012010977846014458963766556998877216801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1254012010977846014458963766556998877216801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1254012010977846014458963766556998877216801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P07AtanP1 * (q11EdgeS003G009082P07AtanDown ^ 2)) = q11EdgeS003G009082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07AtanDown ^ 2) 1 q11EdgeS003G009082P07AtanP1 q11EdgeS003G009082P07AtanP2 q11EdgeS003G009082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b4ffbe2ca57b565 : q11EdgeS003G009082P07AtanP3 = N3.frac (1404276228847884779182477078462872865020228503697611348389665201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanP3_exact : (q11EdgeS003G009082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G009082P07AtanP3 = N3.frac (1404276228847884779182477078462872865020228503697611348389665201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9b4ffbe2ca57b565
  have hBridge2 : q11EdgeS003G009082P07AtanP2 = N3.frac (1254012010977846014458963766556998877216801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b867cce461b4ea5b
  have hBridge3 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge10 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1254012010977846014458963766556998877216801 : Int) * (1119826777219515328401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1404276228847884779182477078462872865020228503697611348389665201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P07AtanP2 * (q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (1404276228847884779182477078462872865020228503697611348389665201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1404276228847884779182477078462872865020228503697611348389665201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1404276228847884779182477078462872865020228503697611348389665201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P07AtanP2 * (q11EdgeS003G009082P07AtanDown ^ 2)) = q11EdgeS003G009082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07AtanDown ^ 2) 2 q11EdgeS003G009082P07AtanP2 q11EdgeS003G009082P07AtanP3 q11EdgeS003G009082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9d55f1bbcfa0b23 : q11EdgeS003G009082P07AtanP4 = N3.frac (1572546123676701393080531258827905858779791106350055904363064920085908956111956673601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanP4_exact : (q11EdgeS003G009082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G009082P07AtanP4 = N3.frac (1572546123676701393080531258827905858779791106350055904363064920085908956111956673601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9d55f1bbcfa0b23
  have hBridge2 : q11EdgeS003G009082P07AtanP3 = N3.frac (1404276228847884779182477078462872865020228503697611348389665201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9b4ffbe2ca57b565
  have hBridge3 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge10 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1404276228847884779182477078462872865020228503697611348389665201 : Int) * (1119826777219515328401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1572546123676701393080531258827905858779791106350055904363064920085908956111956673601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P07AtanP3 * (q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (1572546123676701393080531258827905858779791106350055904363064920085908956111956673601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1572546123676701393080531258827905858779791106350055904363064920085908956111956673601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1572546123676701393080531258827905858779791106350055904363064920085908956111956673601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P07AtanP3 * (q11EdgeS003G009082P07AtanDown ^ 2)) = q11EdgeS003G009082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07AtanDown ^ 2) 3 q11EdgeS003G009082P07AtanP3 q11EdgeS003G009082P07AtanP4 q11EdgeS003G009082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e695e7d4e9b2dd6 : q11EdgeS003G009082P07AtanP5 = N3.frac (1760979257705921889769392088875493623817944312290405111005322865612533234105828018595752079305207082242001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanP5_exact : (q11EdgeS003G009082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G009082P07AtanP5 = N3.frac (1760979257705921889769392088875493623817944312290405111005322865612533234105828018595752079305207082242001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0e695e7d4e9b2dd6
  have hBridge2 : q11EdgeS003G009082P07AtanP4 = N3.frac (1572546123676701393080531258827905858779791106350055904363064920085908956111956673601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9d55f1bbcfa0b23
  have hBridge3 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge10 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1572546123676701393080531258827905858779791106350055904363064920085908956111956673601 : Int) * (1119826777219515328401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1760979257705921889769392088875493623817944312290405111005322865612533234105828018595752079305207082242001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P07AtanP4 * (q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (1760979257705921889769392088875493623817944312290405111005322865612533234105828018595752079305207082242001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1760979257705921889769392088875493623817944312290405111005322865612533234105828018595752079305207082242001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1760979257705921889769392088875493623817944312290405111005322865612533234105828018595752079305207082242001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P07AtanP4 * (q11EdgeS003G009082P07AtanDown ^ 2)) = q11EdgeS003G009082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07AtanDown ^ 2) 4 q11EdgeS003G009082P07AtanP4 q11EdgeS003G009082P07AtanP5 q11EdgeS003G009082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0716cd3aa5af6c3f : q11EdgeS003G009082P07AtanP6 = N3.frac (1971991726907236863696872269649924205591734375631023444630576312866949530458085489886644567949472098776895042428440864870370401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanP6_exact : (q11EdgeS003G009082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G009082P07AtanP6 = N3.frac (1971991726907236863696872269649924205591734375631023444630576312866949530458085489886644567949472098776895042428440864870370401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0716cd3aa5af6c3f
  have hBridge2 : q11EdgeS003G009082P07AtanP5 = N3.frac (1760979257705921889769392088875493623817944312290405111005322865612533234105828018595752079305207082242001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0e695e7d4e9b2dd6
  have hBridge3 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33463812951 : Int) * (-33463812951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119826777219515328401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P07AtanDown ^ 2) = (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanDown) := pow_two q11EdgeS003G009082P07AtanDown
  have hBridge10 : (q11EdgeS003G009082P07AtanDown ^ 2) = N3.frac (1119826777219515328401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1760979257705921889769392088875493623817944312290405111005322865612533234105828018595752079305207082242001 : Int) * (1119826777219515328401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1971991726907236863696872269649924205591734375631023444630576312866949530458085489886644567949472098776895042428440864870370401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P07AtanP5 * (q11EdgeS003G009082P07AtanDown ^ 2)) = N3.frac (1971991726907236863696872269649924205591734375631023444630576312866949530458085489886644567949472098776895042428440864870370401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1971991726907236863696872269649924205591734375631023444630576312866949530458085489886644567949472098776895042428440864870370401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1971991726907236863696872269649924205591734375631023444630576312866949530458085489886644567949472098776895042428440864870370401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P07AtanP5 * (q11EdgeS003G009082P07AtanDown ^ 2)) = q11EdgeS003G009082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P07AtanDown ^ 2) 5 q11EdgeS003G009082P07AtanP5 q11EdgeS003G009082P07AtanP6 q11EdgeS003G009082P07AtanP5_exact hBridge19
def q11EdgeS003G009082P07AtanSeries : QI := ⟨((-127491712234614535830997628756714746318850932506739704003790698757491921185596875256287664043191364798595792059560635947317294881538829333779331854819297911 : Rat) / (5005 * 2 ^ 507)), ((-127491712232707215548895772143524901343405735585595800603840063837618986471939547690442945556094392387260189151260898886546208045540755770948612849226053001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G009082P07AtanShifted : QI := ⟨((36835141937430372722927833012098816547959114735827812508669338712502661811110440550608281931818529593301494103961148518933725637560243541399700869939834281850647261087033 : Rat) / (477313995361328125 * 2 ^ 507)), ((36835141937612268959947942811605482124002786974739934247265565790046587360343541358747981180871946210219718363547012732805240427774499230125497463802401892249070339226311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G009082P07AtanPositive : QI := ⟨((277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409 : Rat) / (477313995361328125 * 2 ^ 507)), ((277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G009082P07AtanValue : QI := ⟨((762298543351 : Rat) / 549755813888), ((95287317919 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_b81fb9619211c22e : q11EdgeS003G009082P07AtanSeries.lo = N3.frac (-127491712234614535830997628756714746318850932506739704003790698757491921185596875256287664043191364798595792059560635947317294881538829333779331854819297911) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b7a7549e459241f : q11EdgeS003G009082P07AtanSeries.hi = N3.frac (-127491712232707215548895772143524901343405735585595800603840063837618986471939547690442945556094392387260189151260898886546208045540755770948612849226053001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanSeries_exact : atser q11EdgeS003G009082P07AtanRatio = q11EdgeS003G009082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082P07AtanRatio q11EdgeS003G009082P07AtanDown q11EdgeS003G009082P07AtanUp q11EdgeS003G009082P07AtanH0 q11EdgeS003G009082P07AtanP6 q11EdgeS003G009082P07AtanSeries
    q11EdgeS003G009082P07AtanDown_exact q11EdgeS003G009082P07AtanUp_exact q11EdgeS003G009082P07AtanH0_exact q11EdgeS003G009082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P07AtanDown = N3.frac (-33463812951) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G009082P07AtanUp = N3.frac (-66927625901) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082P07AtanH0 = N3.frac (969669009106666523625760253384999795897964406686971533233262611934240394905967624135410716443724179257661826659790657133) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f545989703c6e00
  have hBridge7 : q11EdgeS003G009082P07AtanP6 = N3.frac (1971991726907236863696872269649924205591734375631023444630576312866949530458085489886644567949472098776895042428440864870370401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0716cd3aa5af6c3f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-33463812951 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33463812950 rfl
  have hBridge11 : q11EdgeS003G009082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-33463812951 : Int) * (969669009106666523625760253384999795897964406686971533233262611934240394905967624135410716443724179257661826659790657133 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-32448822345127004153745863444445997759102657987028508996779580297229120887401673807729257310633685852514389400956219663116085929483 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanH0) = N3.frac (-32448822345127004153745863444445997759102657987028508996779580297229120887401673807729257310633685852514389400956219663116085929483) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G009082P07AtanDown) = N3.frac (33463812951) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-33463812951) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (33463812951 : Int) * (1971991726907236863696872269649924205591734375631023444630576312866949530458085489886644567949472098776895042428440864870370401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (65990362290143248135004015995303897867249067417793341143813311029110853637206650179133876014881343932663411580384553904586741961150863351 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G009082P07AtanDown) * q11EdgeS003G009082P07AtanP6) = N3.frac (65990362290143248135004015995303897867249067417793341143813311029110853637206650179133876014881343932663411580384553904586741961150863351) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (65990362290143248135004015995303897867249067417793341143813311029110853637206650179133876014881343932663411580384553904586741961150863351 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (65990362290143248135004015995303897867249067417793341143813311029110853637206650179133876014881343932663411580384553904586741961150863351 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G009082P07AtanDown) * q11EdgeS003G009082P07AtanP6) / (13 : Rat)) = N3.frac (65990362290143248135004015995303897867249067417793341143813311029110853637206650179133876014881343932663411580384553904586741961150863351) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-32448822345127004153745863444445997759102657987028508996779580297229120887401673807729257310633685852514389400956219663116085929483 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (65990362290143248135004015995303897867249067417793341143813311029110853637206650179133876014881343932663411580384553904586741961150863351 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-127491712234614535830997628756714746318850932506739704003790698757491921185596875256287664043191364798595792059560635947317294881538829333779331854819297911 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanH0) - (((-q11EdgeS003G009082P07AtanDown) * q11EdgeS003G009082P07AtanP6) / (13 : Rat))) = N3.frac (-127491712234614535830997628756714746318850932506739704003790698757491921185596875256287664043191364798595792059560635947317294881538829333779331854819297911) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-32448822345127004153745863444445997759102657987028508996779580297229120887401673807729257310633685852514389400956219663116085929483 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (65990362290143248135004015995303897867249067417793341143813311029110853637206650179133876014881343932663411580384553904586741961150863351 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-127491712234614485018418665346413682365758616122738346222008787056619240449347382840930363394070726865511260600925807796490377985432322801988021768654517641 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanH0) + (((-q11EdgeS003G009082P07AtanDown) * q11EdgeS003G009082P07AtanP6) / (13 : Rat))) = N3.frac (-127491712234614485018418665346413682365758616122738346222008787056619240449347382840930363394070726865511260600925807796490377985432322801988021768654517641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-66927625901 : Int) * 549755813888 - (-33463812951 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G009082P07AtanUp - q11EdgeS003G009082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-127491712234614485018418665346413682365758616122738346222008787056619240449347382840930363394070726865511260600925807796490377985432322801988021768654517641 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-127491712232707215548895772143524901343405735585595800603840063837618986471939547690442945556094392387260189151260898886546208045540755770948612849226053001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanH0) + (((-q11EdgeS003G009082P07AtanDown) * q11EdgeS003G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P07AtanUp - q11EdgeS003G009082P07AtanDown)) = N3.frac (-127491712232707215548895772143524901343405735585595800603840063837618986471939547690442945556094392387260189151260898886546208045540755770948612849226053001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G009082P07AtanSeries.lo = N3.frac (-127491712234614535830997628756714746318850932506739704003790698757491921185596875256287664043191364798595792059560635947317294881538829333779331854819297911) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b81fb9619211c22e
  have hBridge53 : q11EdgeS003G009082P07AtanSeries.hi = N3.frac (-127491712232707215548895772143524901343405735585595800603840063837618986471939547690442945556094392387260189151260898886546208045540755770948612849226053001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b7a7549e459241f
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-127491712234614535830997628756714746318850932506739704003790698757491921185596875256287664043191364798595792059560635947317294881538829333779331854819297911 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-127491712234614535830997628756714746318850932506739704003790698757491921185596875256287664043191364798595792059560635947317294881538829333779331854819297911 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanH0) - (((-q11EdgeS003G009082P07AtanDown) * q11EdgeS003G009082P07AtanP6) / (13 : Rat))) = q11EdgeS003G009082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-127491712232707215548895772143524901343405735585595800603840063837618986471939547690442945556094392387260189151260898886546208045540755770948612849226053001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-127491712232707215548895772143524901343405735585595800603840063837618986471939547690442945556094392387260189151260898886546208045540755770948612849226053001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G009082P07AtanDown * q11EdgeS003G009082P07AtanH0) + (((-q11EdgeS003G009082P07AtanDown) * q11EdgeS003G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P07AtanUp - q11EdgeS003G009082P07AtanDown)) = q11EdgeS003G009082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4b452416ba954ac2 : q11EdgeS003G009082P07AtanShifted.lo = N3.frac (36835141937430372722927833012098816547959114735827812508669338712502661811110440550608281931818529593301494103961148518933725637560243541399700869939834281850647261087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f092b499ff2f725 : q11EdgeS003G009082P07AtanShifted.hi = N3.frac (36835141937612268959947942811605482124002786974739934247265565790046587360343541358747981180871946210219718363547012732805240427774499230125497463802401892249070339226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanShifted_exact : atanS q11EdgeS003G009082P07AtanReduced = q11EdgeS003G009082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082P07AtanReduced q11EdgeS003G009082P07AtanRatio q11EdgeS003G009082P07AtanIndex q11EdgeS003G009082P07AtanSeries q11EdgeS003G009082P07AtanShifted
    q11EdgeS003G009082P07AtanIndex_exact q11EdgeS003G009082P07AtanRatio_exact q11EdgeS003G009082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G009082P07AtanSeries.lo = N3.frac (-127491712234614535830997628756714746318850932506739704003790698757491921185596875256287664043191364798595792059560635947317294881538829333779331854819297911) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b81fb9619211c22e
  have hBridge9 : q11EdgeS003G009082P07AtanSeries.hi = N3.frac (-127491712232707215548895772143524901343405735585595800603840063837618986471939547690442945556094392387260189151260898886546208045540755770948612849226053001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b7a7549e459241f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-127491712234614535830997628756714746318850932506739704003790698757491921185596875256287664043191364798595792059560635947317294881538829333779331854819297911 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (36835141937430372722927833012098816547959114735827812508669338712502661811110440550608281931818529593301494103961148518933725637560243541399700869939834281850647261087033 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G009082P07AtanSeries.lo) = N3.frac (36835141937430372722927833012098816547959114735827812508669338712502661811110440550608281931818529593301494103961148518933725637560243541399700869939834281850647261087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-127491712232707215548895772143524901343405735585595800603840063837618986471939547690442945556094392387260189151260898886546208045540755770948612849226053001 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (36835141937612268959947942811605482124002786974739934247265565790046587360343541358747981180871946210219718363547012732805240427774499230125497463802401892249070339226311 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G009082P07AtanSeries.hi) = N3.frac (36835141937612268959947942811605482124002786974739934247265565790046587360343541358747981180871946210219718363547012732805240427774499230125497463802401892249070339226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G009082P07AtanShifted.lo = N3.frac (36835141937430372722927833012098816547959114735827812508669338712502661811110440550608281931818529593301494103961148518933725637560243541399700869939834281850647261087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b452416ba954ac2
  have hBridge21 : q11EdgeS003G009082P07AtanShifted.hi = N3.frac (36835141937612268959947942811605482124002786974739934247265565790046587360343541358747981180871946210219718363547012732805240427774499230125497463802401892249070339226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f092b499ff2f725
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (36835141937430372722927833012098816547959114735827812508669338712502661811110440550608281931818529593301494103961148518933725637560243541399700869939834281850647261087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (36835141937430372722927833012098816547959114735827812508669338712502661811110440550608281931818529593301494103961148518933725637560243541399700869939834281850647261087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G009082P07AtanSeries.lo) = q11EdgeS003G009082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (36835141937612268959947942811605482124002786974739934247265565790046587360343541358747981180871946210219718363547012732805240427774499230125497463802401892249070339226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (36835141937612268959947942811605482124002786974739934247265565790046587360343541358747981180871946210219718363547012732805240427774499230125497463802401892249070339226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G009082P07AtanSeries.hi) = q11EdgeS003G009082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G009082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7b847bede76afb59 : q11EdgeS003G009082P07AtanPositive.lo = N3.frac (277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02e9e3ede87b974d : q11EdgeS003G009082P07AtanPositive.hi = N3.frac (277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P07AtanPositive_exact : atanP q11EdgeS003G009082P07AtanMagnitude = q11EdgeS003G009082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082P07AtanMagnitude q11EdgeS003G009082P07AtanReduced q11EdgeS003G009082P07AtanShifted q11EdgeS003G009082P07AtanPositive
    q11EdgeS003G009082P07AtanReduced_exact q11EdgeS003G009082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P07AtanMagnitude = N3.frac (792396605019331825187) (147619306768750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (147619306768750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147619306768749999999 rfl
  have hInt7 : (1 : Int) * 147619306768750000000 < (792396605019331825187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644777298250581825186 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082P07AtanShifted.lo = N3.frac (36835141937430372722927833012098816547959114735827812508669338712502661811110440550608281931818529593301494103961148518933725637560243541399700869939834281850647261087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b452416ba954ac2
  have hBridge24 : q11EdgeS003G009082P07AtanShifted.hi = N3.frac (36835141937612268959947942811605482124002786974739934247265565790046587360343541358747981180871946210219718363547012732805240427774499230125497463802401892249070339226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f092b499ff2f725
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (36835141937612268959947942811605482124002786974739934247265565790046587360343541358747981180871946210219718363547012732805240427774499230125497463802401892249070339226311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P07AtanShifted.hi) = N3.frac (277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (36835141937430372722927833012098816547959114735827812508669338712502661811110440550608281931818529593301494103961148518933725637560243541399700869939834281850647261087033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P07AtanShifted.lo) = N3.frac (277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082P07AtanPositive.lo = N3.frac (277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b847bede76afb59
  have hBridge46 : q11EdgeS003G009082P07AtanPositive.hi = N3.frac (277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02e9e3ede87b974d
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P07AtanShifted.hi) = q11EdgeS003G009082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P07AtanShifted.lo) = q11EdgeS003G009082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082P07AtanValue_exact : atanI q11EdgeS003G009082P07AtanArgument = q11EdgeS003G009082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082P07AtanArgument q11EdgeS003G009082P07AtanMagnitude q11EdgeS003G009082P07AtanPositive q11EdgeS003G009082P07AtanValue
    q11EdgeS003G009082P07AtanMagnitude_exact q11EdgeS003G009082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P07AtanArgument = N3.frac (792396605019331825187) (147619306768750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (147619306768750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147619306768749999999 rfl
  have hInt7 : (0 : Int) * 147619306768750000000 ≤ (792396605019331825187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792396605019331825187 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P07AtanPositive.lo = N3.frac (277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b847bede76afb59
  have hBridge10 : q11EdgeS003G009082P07AtanPositive.hi = N3.frac (277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02e9e3ede87b974d
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1524597086702 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39070487877091607954483347452099897217923041582071365926620229812782255222647712742882599717051063485808069601039934640100767096773666865095027284848772440225656428560384 rfl
  have hInt13 : (277311084441246467611951045739086228717596507919085024491446759604276019440121704580496348621915154368755390496015881885389057741980981664610610554570739168724846215300409 : Int) * 1099511627776 < ((1524597086702 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 160921211250352118356747297477369508993555149829617345882020801648657559853101751944504690469608486154575082914321859249073212017144257844767146550415227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G009082P07AtanPositive.lo) = N3.frac (1524597086702) 1099511627776 := root129_rdn_cert (1524597086702 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1524597086704 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39075817501423912191594023751974496458210128070068211031379949498201205787636636042270834480384442230429412044417743890721790317249783993375555666631371359772639003410431 rfl
  have hInt17 : (277311084441428363849971114034230112925196333382644493261100377638878388548398010545943246946347318309110551206535043847462488294772046322782277044002896402672580162616007 : Int) * 1099511627776 ≤ (1524597086704 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 160915881626019814119636621177494909753268063341620500777261081963238609288112828645116455706275107409953740470944049998452188796668140716486618168632628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G009082P07AtanPositive.hi) = N3.frac (1524597086704) 1099511627776 := root129_rup_cert (1524597086704 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082P07AtanValue.lo = N3.frac (762298543351) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G009082P07AtanValue.hi = N3.frac (95287317919) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1524597086702 : Int) * 549755813888 = (762298543351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082P07AtanPositive.lo) = q11EdgeS003G009082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1524597086704 : Int) * 68719476736 = (95287317919 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082P07AtanPositive.hi) = q11EdgeS003G009082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082P07 : EV := ⟨⟨((-686758160457 : Rat) / 1099511627776), ((-686758160453 : Rat) / 1099511627776)⟩, ⟨((268046872055 : Rat) / 1099511627776), ((536093744113 : Rat) / 2199023255552)⟩, ⟨((762298543351 : Rat) / 549755813888), ((95287317919 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G009082P07AtU_exact : edge q11EdgeS003G009082P07U q11EdgeS003G009082Y = q11EdgeS003G009082P07 := by
  refine q11Edge082_exact q11EdgeS003G009082P07U q11EdgeS003G009082Y q11EdgeS003G009082P07LogArgument q11EdgeS003G009082P07AtanArgument q11EdgeS003G009082P07LogValue q11EdgeS003G009082P07AtanValue q11EdgeS003G009082P07
    q11EdgeS003G009082P07LogArgument_exact q11EdgeS003G009082P07AtanArgument_exact q11EdgeS003G009082P07LogValue_exact q11EdgeS003G009082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P07U = N3.frac (792396605019331825187) (631648678623485080625) := rfl
  have hBridge5 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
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
  have hInt17 : 0 < (631648678623485080625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631648678623485080624 rfl
  have hInt18 : (0 : Int) * 631648678623485080625 ≤ (792396605019331825187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792396605019331825187 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082P07LogValue.lo = N3.frac (268046872055) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G009082P07LogValue.hi = N3.frac (536093744113) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (268046872055 : Int) * (1099511627776 : Int) = (268046872055 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.lo) = N3.frac (268046872055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (536093744113 : Int) * (2199023255552 : Int) = (536093744113 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.hi) = N3.frac (536093744113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082P07AtanValue.lo = N3.frac (762298543351) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G009082P07AtanValue.hi = N3.frac (95287317919) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((268046872055 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-831464755721 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.lo) - (1 : Rat)) = N3.frac (-831464755721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (631648678623485080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (694505066815867576020044349440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (792396605019331825187 : Int) * (-831464755721 : Int) * (694505066815867576020044349440000 : Int) = (-658849849626548458511750030144827 : Int) * 631648678623485080625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.lo) - (1 : Rat))) = N3.frac (-658849849626548458511750030144827) (694505066815867576020044349440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (762298543351 : Int) * (4340656667599172350125277184 : Int) = (1406624781503781745088515625 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082P07AtanValue.lo) = N3.frac (1406624781503781745088515625) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (694505066815867576020044349440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (694505066815867576020044349440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-658849849626548458511750030144827 : Int) * 4340656667599172350125277184 + (1406624781503781745088515625 : Int) * 694505066815867576020044349440000) * (694505066815867576020044349440000 : Int) = (-433789884585943379297587530144827 : Int) * 694505066815867576020044349440000 * 4340656667599172350125277184 := rfl
  have hBridge57 : ((q11EdgeS003G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P07AtanValue.lo)) = N3.frac (-433789884585943379297587530144827) (694505066815867576020044349440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((536093744113 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1662929511439 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1662929511439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (631648678623485080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1389010133631735152040088698880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (792396605019331825187 : Int) * (-1662929511439 : Int) * (1389010133631735152040088698880000 : Int) = (-1317699699250719727208442064814093 : Int) * 631648678623485080625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1317699699250719727208442064814093) (1389010133631735152040088698880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (542582083449896543765659648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (95287317919 : Int) * (542582083449896543765659648 : Int) = (175828097688203373302890625 : Int) * 1010637885797576129 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082P07AtanValue.hi) = N3.frac (175828097688203373302890625) (542582083449896543765659648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1389010133631735152040088698880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (542582083449896543765659648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1389010133631735152040088698880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1317699699250719727208442064814093 : Int) * 542582083449896543765659648 + (175828097688203373302890625 : Int) * 1389010133631735152040088698880000) * (1389010133631735152040088698880000 : Int) = (-867579769168919091553042064814093 : Int) * 1389010133631735152040088698880000 * 542582083449896543765659648 := rfl
  have hBridge77 : ((q11EdgeS003G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P07AtanValue.hi)) = N3.frac (-867579769168919091553042064814093) (1389010133631735152040088698880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (694505066815867576020044349440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-686758160457 : Int) * 694505066815867576020044349440000 ≤ (-433789884585943379297587530144827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677314105976618001593494298165248 rfl
  have hInt80 : (-433789884585943379297587530144827 : Int) * 1099511627776 < ((-686758160457 : Int)+1) * 694505066815867576020044349440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17190960839249574426550051274751 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P07AtanValue.lo))) = N3.frac (-686758160457) 1099511627776 := root129_rdn_cert (-686758160457 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1389010133631735152040088698880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-686758160453 : Int)-1) * 1389010133631735152040088698880000 < (-867579769168919091553042064814093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450582231250867577479640836472831 rfl
  have hInt84 : (-867579769168919091553042064814093 : Int) * 1099511627776 ≤ (-686758160453 : Int) * 1389010133631735152040088698880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 938427902380867574560447862407168 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P07AtanValue.hi))) = N3.frac (-686758160453) 1099511627776 := root129_rup_cert (-686758160453 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082P07.g.lo = N3.frac (-686758160457) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-686758160457 : Int) * 1099511627776 = (-686758160457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P07AtanValue.lo))) = q11EdgeS003G009082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082P07.g.hi = N3.frac (-686758160453) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-686758160453 : Int) * 1099511627776 = (-686758160453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P07AtanValue.hi))) = q11EdgeS003G009082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082P07.l.lo = N3.frac (268046872055) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (268046872055 : Int) * 1099511627776 = (268046872055 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.lo) = q11EdgeS003G009082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082P07.l.hi = N3.frac (536093744113) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (536093744113 : Int) * 2199023255552 = (536093744113 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P07LogValue.hi) = q11EdgeS003G009082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082P07.a.lo = N3.frac (762298543351) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (762298543351 : Int) * 549755813888 = (762298543351 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G009082P07AtanValue.lo = q11EdgeS003G009082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082P07.a.hi = N3.frac (95287317919) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (95287317919 : Int) * 68719476736 = (95287317919 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G009082P07AtanValue.hi = q11EdgeS003G009082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082P07_exact : edge (q11EdgeS003G009082X - pinnedEdge 7) q11EdgeS003G009082Y = q11EdgeS003G009082P07 := by
  rw [q11EdgeS003G009082P07U_exact]
  exact q11EdgeS003G009082P07AtU_exact

end Li2Lean.P0.Q11Data
end
