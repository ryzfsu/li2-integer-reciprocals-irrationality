/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082P06U : Rat := ((6010649055371643880449 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082P06LogArgument : Rat := ((59411098418455242373375248825265190604441601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082P06AtanArgument : Rat := ((6010649055371643880449 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082P06U_exact : q11EdgeS004G024082X - pinnedEdge 6 = q11EdgeS004G024082P06U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 32 - (32 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (6010649055371643880449 : Int) * 5887976825446319005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G024082X - pinnedEdge 6) = N3.frac (6010649055371643880449) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082P06U = N3.frac (6010649055371643880449) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6010649055371643880449 : Int) * 5887976825446319005000 = (6010649055371643880449 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X - pinnedEdge 6) = q11EdgeS004G024082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082P06LogArgument_exact : q11EdgeS004G024082P06U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082P06LogArgument := by
  have hBridge1 : q11EdgeS004G024082P06U = N3.frac (6010649055371643880449) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6010649055371643880449 : Int) * (6010649055371643880449 : Int) * (34668271096992912541193318904224190025000000 : Int) = (36127902066840034902772748825265190604441601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082P06U * q11EdgeS004G024082P06U) = N3.frac (36127902066840034902772748825265190604441601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06U ^ 2) = (q11EdgeS004G024082P06U * q11EdgeS004G024082P06U) := pow_two q11EdgeS004G024082P06U
  have hBridge8 : (q11EdgeS004G024082P06U ^ 2) = N3.frac (36127902066840034902772748825265190604441601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((36127902066840034902772748825265190604441601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (59411098418455242373375248825265190604441601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082P06U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (59411098418455242373375248825265190604441601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082P06LogArgument = N3.frac (59411098418455242373375248825265190604441601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59411098418455242373375248825265190604441601 : Int) * 34668271096992912541193318904224190025000000 = (59411098418455242373375248825265190604441601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082P06U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082P06AtanArgument_exact : q11EdgeS004G024082P06U / q11EdgeS004G024082Y = q11EdgeS004G024082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G024082P06U = N3.frac (6010649055371643880449) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6010649055371643880449 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (6010649055371643880449 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082P06U / q11EdgeS004G024082Y) = N3.frac (6010649055371643880449) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082P06AtanArgument = N3.frac (6010649055371643880449) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6010649055371643880449 : Int) * 4825266453950000000000 = (6010649055371643880449 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082P06U / q11EdgeS004G024082Y) = q11EdgeS004G024082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082P06LogK : Int := 1
def q11EdgeS004G024082P06LogDown : Rat := ((471058921191 : Rat) / 549755813888)
def q11EdgeS004G024082P06LogUp : Rat := ((942117842383 : Rat) / 1099511627776)
def q11EdgeS004G024082P06LogY : Rat := ((-78696892697 : Rat) / 1020814735079)
theorem q11EdgeS004G024082P06LogK_exact : logRed q11EdgeS004G024082P06LogArgument = q11EdgeS004G024082P06LogK := by
  have hBridge1 : q11EdgeS004G024082P06LogArgument = N3.frac (59411098418455242373375248825265190604441601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5436081553590510080309132620704242235118401 : Int) * 59411098418455242373375248825265190604441601 + (-9315825853776953227232166021569758776802589 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082P06LogArgument.num = (59411098418455242373375248825265190604441601 : Int) ∧ q11EdgeS004G024082P06LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (5436081553590510080309132620704242235118401) (-9315825853776953227232166021569758776802589) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 59411098418455242373375248825265190604441601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (59411098418455242373375248825265190604441601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 59411098418455242373375248825265190604441601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69336542193985825082386637808448380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59411098418455242373375248825265190604441601 : Int) * 1 * (69336542193985825082386637808448380050000000 : Int) = (59411098418455242373375248825265190604441601 : Int) * 34668271096992912541193318904224190025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082P06LogArgument / pow2z (1 : Int)) = N3.frac (59411098418455242373375248825265190604441601) (69336542193985825082386637808448380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (69336542193985825082386637808448380050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69336542193985825082386637808448380049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (59411098418455242373375248825265190604441601 : Int) * 3 ≤ (4 : Int) * 69336542193985825082386637808448380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99112873520577573209420804757997948386675197 rfl
  have hBridge42 : (q11EdgeS004G024082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (69336542193985825082386637808448380050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69336542193985825082386637808448380049999999 rfl
  have hInt45 : (2 : Int) * 69336542193985825082386637808448380050000000 ≤ (59411098418455242373375248825265190604441601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39560210867394076955352470858898811713324803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G024082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 59411098418455242373375248825265190604441601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G024082P06LogDown_exact : rdn (q11EdgeS004G024082P06LogArgument / pow2z q11EdgeS004G024082P06LogK) = q11EdgeS004G024082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P06LogArgument = N3.frac (59411098418455242373375248825265190604441601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69336542193985825082386637808448380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59411098418455242373375248825265190604441601 : Int) * 1 * (69336542193985825082386637808448380050000000 : Int) = (59411098418455242373375248825265190604441601 : Int) * 34668271096992912541193318904224190025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P06LogArgument / pow2z q11EdgeS004G024082P06LogK) = N3.frac (59411098418455242373375248825265190604441601) (69336542193985825082386637808448380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (69336542193985825082386637808448380050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (942117842382 : Int) * 69336542193985825082386637808448380050000000 ≤ (59411098418455242373375248825265190604441601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9432718040272795933668692431352771941509376 rfl
  have hInt18 : (59411098418455242373375248825265190604441601 : Int) * 1099511627776 < ((942117842382 : Int)+1) * 69336542193985825082386637808448380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59903824153713029148717945377095608108490623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082P06LogArgument / pow2z q11EdgeS004G024082P06LogK)) = N3.frac (942117842382) 1099511627776 := root129_rdn_cert (942117842382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P06LogDown = N3.frac (471058921191) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (942117842382 : Int) * 549755813888 = (471058921191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082P06LogArgument / pow2z q11EdgeS004G024082P06LogK)) = q11EdgeS004G024082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P06LogUp_exact : rup (q11EdgeS004G024082P06LogArgument / pow2z q11EdgeS004G024082P06LogK) = q11EdgeS004G024082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P06LogArgument = N3.frac (59411098418455242373375248825265190604441601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69336542193985825082386637808448380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59411098418455242373375248825265190604441601 : Int) * 1 * (69336542193985825082386637808448380050000000 : Int) = (59411098418455242373375248825265190604441601 : Int) * 34668271096992912541193318904224190025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P06LogArgument / pow2z q11EdgeS004G024082P06LogK) = N3.frac (59411098418455242373375248825265190604441601) (69336542193985825082386637808448380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (69336542193985825082386637808448380050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((942117842383 : Int)-1) * 69336542193985825082386637808448380050000000 < (59411098418455242373375248825265190604441601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9432718040272795933668692431352771941509375 rfl
  have hInt18 : (59411098418455242373375248825265190604441601 : Int) * 1099511627776 ≤ (942117842383 : Int) * 69336542193985825082386637808448380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59903824153713029148717945377095608108490624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082P06LogArgument / pow2z q11EdgeS004G024082P06LogK)) = N3.frac (942117842383) 1099511627776 := root129_rup_cert (942117842383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P06LogUp = N3.frac (942117842383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (942117842383 : Int) * 1099511627776 = (942117842383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082P06LogArgument / pow2z q11EdgeS004G024082P06LogK)) = q11EdgeS004G024082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P06LogY_exact : logCoordinate q11EdgeS004G024082P06LogDown = q11EdgeS004G024082P06LogY := by
  have hBridge1 : q11EdgeS004G024082P06LogDown = N3.frac (471058921191) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471058921191 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-78696892697 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082P06LogDown - (1 : Rat)) = N3.frac (-78696892697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((471058921191 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1020814735079 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082P06LogDown + (1 : Rat)) = N3.frac (1020814735079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-78696892697 : Int) * 549755813888 * (1020814735079 : Int) = (-78696892697 : Int) * 549755813888 * (1020814735079 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082P06LogDown - (1 : Rat)) / (q11EdgeS004G024082P06LogDown + (1 : Rat))) = N3.frac (-78696892697) (1020814735079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082P06LogDown = ((q11EdgeS004G024082P06LogDown - (1 : Rat)) / (q11EdgeS004G024082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082P06LogDown = N3.frac (-78696892697) (1020814735079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt23 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-78696892697 : Int) * 1020814735079 = (-78696892697 : Int) * 1020814735079 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082P06LogDown = q11EdgeS004G024082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082P06LogH0 : Rat := ((4266140301412904747361340365759504765447859617290963468685388049292708246609206035373974701805343604433383139377359144115628 : Rat) / 4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465)
def q11EdgeS004G024082P06LogH1 : Rat := ((1366815565970779025355777988640551941734606440216326964936332442716427000556284633113026472714697507 : Rat) / 4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865)
def q11EdgeS004G024082P06LogH2 : Rat := ((787522712336289715212715440141178381212223539572998585465815619350819788128 : Rat) / 3920891465726738803599279448736246662355455725151277059447594355016727730265)
def q11EdgeS004G024082P06LogH3 : Rat := ((108002928826467359617877965991990952611502532593935 : Rat) / 752525040547531560526417485713467302659485973786133)
def q11EdgeS004G024082P06LogH4 : Rat := ((11518428765179966671902932 : Rat) / 103164209612086486360487859)
def q11EdgeS004G024082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P06LogP1 : Rat := ((6193200920163131933809 : Rat) / 1042062723354408953136241)
def q11EdgeS004G024082P06LogP2 : Rat := ((38355737637509464085121167836388263957248481 : Rat) / 1085894719404807446647067078951612269349907610081)
def q11EdgeS004G024082P06LogP3 : Rat := ((237544789630159285134156938886539254910464603215300799608257794129 : Rat) / 1131570408579145397864149913055193841949626471905130464487040217898045521)
def q11EdgeS004G024082P06LogP4 : Rat := ((1471162609717460085338023051429130736567060878153569960083753708814612482281660376807361 : Rat) / 1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561)
def q11EdgeS004G024082P06LogP5 : Rat := ((9111205628211768342049427271925061660324052230448762569139688335349503816832866368082451813856076413395968049 : Rat) / 1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201)
def q11EdgeS004G024082P06LogP6 : Rat := ((56427527080436630244269018122169430886905686374523555286005707756794667983549944128573871225802889950586611091879962260676946868641 : Rat) / 1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441)
theorem q11EdgeS004G024082P06LogH6_exact : hsum (q11EdgeS004G024082P06LogY ^ 2) 6 0 = q11EdgeS004G024082P06LogH6 := by
  have hBridge1 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt2 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge6 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge8 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082P06LogH5_exact : hsum (q11EdgeS004G024082P06LogY ^ 2) 5 1 = q11EdgeS004G024082P06LogH5 := by
  have hBridge1 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt2 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge6 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge8 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6193200920163131933809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1042062723354408953136241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH6)) = q11EdgeS004G024082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 5 0 q11EdgeS004G024082P06LogH6 q11EdgeS004G024082P06LogH5 q11EdgeS004G024082P06LogH6_exact hBridge32
theorem q11EdgeS004G024082P06LogH4_exact : hsum (q11EdgeS004G024082P06LogY ^ 2) 4 2 = q11EdgeS004G024082P06LogH4 := by
  have hBridge1 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt2 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge6 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge8 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P06LogH4 = N3.frac (11518428765179966671902932) (103164209612086486360487859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11462689956898498484498651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6193200920163131933809 : Int) * (1 : Int) * (11462689956898498484498651 : Int) = (6193200920163131933809 : Int) * 1042062723354408953136241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH5) = N3.frac (6193200920163131933809) (11462689956898498484498651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11462689956898498484498651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103164209612086486360487859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11462689956898498484498651 + (6193200920163131933809 : Int) * 9) * (103164209612086486360487859 : Int) = (11518428765179966671902932 : Int) * 9 * 11462689956898498484498651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH5)) = N3.frac (11518428765179966671902932) (103164209612086486360487859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103164209612086486360487859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103164209612086486360487859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11518428765179966671902932 : Int) * 103164209612086486360487859 = (11518428765179966671902932 : Int) * 103164209612086486360487859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH5)) = q11EdgeS004G024082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 4 1 q11EdgeS004G024082P06LogH5 q11EdgeS004G024082P06LogH4 q11EdgeS004G024082P06LogH5_exact hBridge32
theorem q11EdgeS004G024082P06LogH3_exact : hsum (q11EdgeS004G024082P06LogY ^ 2) 3 3 = q11EdgeS004G024082P06LogH3 := by
  have hBridge1 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt2 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge6 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge8 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P06LogH3 = N3.frac (108002928826467359617877965991990952611502532593935) (752525040547531560526417485713467302659485973786133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P06LogH4 = N3.frac (11518428765179966671902932) (103164209612086486360487859) := rfl
  have hInt19 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103164209612086486360487859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107503577221075937218059640816209614665640853398019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6193200920163131933809 : Int) * (11518428765179966671902932 : Int) * (107503577221075937218059640816209614665640853398019 : Int) = (71335943627346057116903596540191135123097027988 : Int) * 1042062723354408953136241 * 103164209612086486360487859 := rfl
  have hBridge23 : ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH4) = N3.frac (71335943627346057116903596540191135123097027988) (107503577221075937218059640816209614665640853398019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107503577221075937218059640816209614665640853398019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (752525040547531560526417485713467302659485973786133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 107503577221075937218059640816209614665640853398019 + (71335943627346057116903596540191135123097027988 : Int) * 7) * (752525040547531560526417485713467302659485973786133 : Int) = (108002928826467359617877965991990952611502532593935 : Int) * 7 * 107503577221075937218059640816209614665640853398019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH4)) = N3.frac (108002928826467359617877965991990952611502532593935) (752525040547531560526417485713467302659485973786133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (752525040547531560526417485713467302659485973786133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (752525040547531560526417485713467302659485973786133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108002928826467359617877965991990952611502532593935 : Int) * 752525040547531560526417485713467302659485973786133 = (108002928826467359617877965991990952611502532593935 : Int) * 752525040547531560526417485713467302659485973786133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH4)) = q11EdgeS004G024082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 3 2 q11EdgeS004G024082P06LogH4 q11EdgeS004G024082P06LogH3 q11EdgeS004G024082P06LogH4_exact hBridge32
theorem q11EdgeS004G024082P06LogH2_exact : hsum (q11EdgeS004G024082P06LogY ^ 2) 2 4 = q11EdgeS004G024082P06LogH2 := by
  have hBridge1 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt2 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge6 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge8 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P06LogH2 = N3.frac (787522712336289715212715440141178381212223539572998585465815619350819788128) (3920891465726738803599279448736246662355455725151277059447594355016727730265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P06LogH3 = N3.frac (108002928826467359617877965991990952611502532593935) (752525040547531560526417485713467302659485973786133) := rfl
  have hInt19 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (752525040547531560526417485713467302659485973786133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (784178293145347760719855889747249332471091145030255411889518871003345546053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6193200920163131933809 : Int) * (108002928826467359617877965991990952611502532593935 : Int) * (784178293145347760719855889747249332471091145030255411889518871003345546053 : Int) = (668883838188390898571910078785809748226478908548634715259349669494848415 : Int) * 1042062723354408953136241 * 752525040547531560526417485713467302659485973786133 := rfl
  have hBridge23 : ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH3) = N3.frac (668883838188390898571910078785809748226478908548634715259349669494848415) (784178293145347760719855889747249332471091145030255411889518871003345546053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (784178293145347760719855889747249332471091145030255411889518871003345546053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3920891465726738803599279448736246662355455725151277059447594355016727730265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 784178293145347760719855889747249332471091145030255411889518871003345546053 + (668883838188390898571910078785809748226478908548634715259349669494848415 : Int) * 5) * (3920891465726738803599279448736246662355455725151277059447594355016727730265 : Int) = (787522712336289715212715440141178381212223539572998585465815619350819788128 : Int) * 5 * 784178293145347760719855889747249332471091145030255411889518871003345546053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH3)) = N3.frac (787522712336289715212715440141178381212223539572998585465815619350819788128) (3920891465726738803599279448736246662355455725151277059447594355016727730265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3920891465726738803599279448736246662355455725151277059447594355016727730265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3920891465726738803599279448736246662355455725151277059447594355016727730265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (787522712336289715212715440141178381212223539572998585465815619350819788128 : Int) * 3920891465726738803599279448736246662355455725151277059447594355016727730265 = (787522712336289715212715440141178381212223539572998585465815619350819788128 : Int) * 3920891465726738803599279448736246662355455725151277059447594355016727730265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH3)) = q11EdgeS004G024082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 2 3 q11EdgeS004G024082P06LogH3 q11EdgeS004G024082P06LogH2 q11EdgeS004G024082P06LogH3_exact hBridge32
theorem q11EdgeS004G024082P06LogH1_exact : hsum (q11EdgeS004G024082P06LogY ^ 2) 1 5 = q11EdgeS004G024082P06LogH1 := by
  have hBridge1 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt2 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge6 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge8 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P06LogH1 = N3.frac (1366815565970779025355777988640551941734606440216326964936332442716427000556284633113026472714697507) (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P06LogH2 = N3.frac (787522712336289715212715440141178381212223539572998585465815619350819788128) (3920891465726738803599279448736246662355455725151277059447594355016727730265) := rfl
  have hInt19 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3920891465726738803599279448736246662355455725151277059447594355016727730265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6193200920163131933809 : Int) * (787522712336289715212715440141178381212223539572998585465815619350819788128 : Int) * (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 : Int) = (4877286386690474916623855021151279035943916553828325466304922019681726977636670950986784300019552 : Int) * 1042062723354408953136241 * 3920891465726738803599279448736246662355455725151277059447594355016727730265 := rfl
  have hBridge23 : ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH2) = N3.frac (4877286386690474916623855021151279035943916553828325466304922019681726977636670950986784300019552) (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 + (4877286386690474916623855021151279035943916553828325466304922019681726977636670950986784300019552 : Int) * 3) * (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 : Int) = (1366815565970779025355777988640551941734606440216326964936332442716427000556284633113026472714697507 : Int) * 3 * 4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH2)) = N3.frac (1366815565970779025355777988640551941734606440216326964936332442716427000556284633113026472714697507) (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1366815565970779025355777988640551941734606440216326964936332442716427000556284633113026472714697507 : Int) * 4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 = (1366815565970779025355777988640551941734606440216326964936332442716427000556284633113026472714697507 : Int) * 4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH2)) = q11EdgeS004G024082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 1 4 q11EdgeS004G024082P06LogH2 q11EdgeS004G024082P06LogH1 q11EdgeS004G024082P06LogH2_exact hBridge32
theorem q11EdgeS004G024082P06LogH0_exact : hsum (q11EdgeS004G024082P06LogY ^ 2) 0 6 = q11EdgeS004G024082P06LogH0 := by
  have hBridge1 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt2 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge6 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge8 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P06LogH0 = N3.frac (4266140301412904747361340365759504765447859617290963468685388049292708246609206035373974701805343604433383139377359144115628) (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P06LogH1 = N3.frac (1366815565970779025355777988640551941734606440216326964936332442716427000556284633113026472714697507) (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865) := rfl
  have hInt19 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6193200920163131933809 : Int) * (1366815565970779025355777988640551941734606440216326964936332442716427000556284633113026472714697507 : Int) * (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 : Int) = (8464963420863520619387163563356920142377160674637957400714536791742318646902457955189186245748977582036665218253381314163 : Int) * 1042062723354408953136241 * 4085814838752265651317462400858201988095987570987495918410082562090235820735943886486119065244033865 := rfl
  have hBridge23 : ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH1) = N3.frac (8464963420863520619387163563356920142377160674637957400714536791742318646902457955189186245748977582036665218253381314163) (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 + (8464963420863520619387163563356920142377160674637957400714536791742318646902457955189186245748977582036665218253381314163 : Int) * 1) * (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 : Int) = (4266140301412904747361340365759504765447859617290963468685388049292708246609206035373974701805343604433383139377359144115628 : Int) * 1 * 4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH1)) = N3.frac (4266140301412904747361340365759504765447859617290963468685388049292708246609206035373974701805343604433383139377359144115628) (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4266140301412904747361340365759504765447859617290963468685388049292708246609206035373974701805343604433383139377359144115628 : Int) * 4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 = (4266140301412904747361340365759504765447859617290963468685388049292708246609206035373974701805343604433383139377359144115628 : Int) * 4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P06LogY ^ 2) * q11EdgeS004G024082P06LogH1)) = q11EdgeS004G024082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 0 5 q11EdgeS004G024082P06LogH1 q11EdgeS004G024082P06LogH0 q11EdgeS004G024082P06LogH1_exact hBridge32
theorem q11EdgeS004G024082P06LogP0_exact : (q11EdgeS004G024082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P06LogP0 := by
  have hBridge1 : q11EdgeS004G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082P06LogP1_exact : (q11EdgeS004G024082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P06LogP1 := by
  have hBridge1 : q11EdgeS004G024082P06LogP1 = N3.frac (6193200920163131933809) (1042062723354408953136241) := rfl
  have hBridge2 : q11EdgeS004G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt4 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge8 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge10 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6193200920163131933809 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1 * 1042062723354408953136241 := rfl
  have hBridge15 : (q11EdgeS004G024082P06LogP0 * (q11EdgeS004G024082P06LogY ^ 2)) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6193200920163131933809 : Int) * 1042062723354408953136241 = (6193200920163131933809 : Int) * 1042062723354408953136241 := rfl
  have hBridge19 : (q11EdgeS004G024082P06LogP0 * (q11EdgeS004G024082P06LogY ^ 2)) = q11EdgeS004G024082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 0 q11EdgeS004G024082P06LogP0 q11EdgeS004G024082P06LogP1 q11EdgeS004G024082P06LogP0_exact hBridge19
theorem q11EdgeS004G024082P06LogP2_exact : (q11EdgeS004G024082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P06LogP2 := by
  have hBridge1 : q11EdgeS004G024082P06LogP2 = N3.frac (38355737637509464085121167836388263957248481) (1085894719404807446647067078951612269349907610081) := rfl
  have hBridge2 : q11EdgeS004G024082P06LogP1 = N3.frac (6193200920163131933809) (1042062723354408953136241) := rfl
  have hBridge3 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt4 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge8 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge10 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge9.trans hBridge8
  have hInt11 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1085894719404807446647067078951612269349907610081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6193200920163131933809 : Int) * (6193200920163131933809 : Int) * (1085894719404807446647067078951612269349907610081 : Int) = (38355737637509464085121167836388263957248481 : Int) * 1042062723354408953136241 * 1042062723354408953136241 := rfl
  have hBridge15 : (q11EdgeS004G024082P06LogP1 * (q11EdgeS004G024082P06LogY ^ 2)) = N3.frac (38355737637509464085121167836388263957248481) (1085894719404807446647067078951612269349907610081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1085894719404807446647067078951612269349907610081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1085894719404807446647067078951612269349907610081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38355737637509464085121167836388263957248481 : Int) * 1085894719404807446647067078951612269349907610081 = (38355737637509464085121167836388263957248481 : Int) * 1085894719404807446647067078951612269349907610081 := rfl
  have hBridge19 : (q11EdgeS004G024082P06LogP1 * (q11EdgeS004G024082P06LogY ^ 2)) = q11EdgeS004G024082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 1 q11EdgeS004G024082P06LogP1 q11EdgeS004G024082P06LogP2 q11EdgeS004G024082P06LogP1_exact hBridge19
theorem q11EdgeS004G024082P06LogP3_exact : (q11EdgeS004G024082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P06LogP3 := by
  have hBridge1 : q11EdgeS004G024082P06LogP3 = N3.frac (237544789630159285134156938886539254910464603215300799608257794129) (1131570408579145397864149913055193841949626471905130464487040217898045521) := rfl
  have hBridge2 : q11EdgeS004G024082P06LogP2 = N3.frac (38355737637509464085121167836388263957248481) (1085894719404807446647067078951612269349907610081) := rfl
  have hBridge3 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt4 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge8 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge10 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge9.trans hBridge8
  have hInt11 : (1085894719404807446647067078951612269349907610081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1131570408579145397864149913055193841949626471905130464487040217898045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38355737637509464085121167836388263957248481 : Int) * (6193200920163131933809 : Int) * (1131570408579145397864149913055193841949626471905130464487040217898045521 : Int) = (237544789630159285134156938886539254910464603215300799608257794129 : Int) * 1085894719404807446647067078951612269349907610081 * 1042062723354408953136241 := rfl
  have hBridge15 : (q11EdgeS004G024082P06LogP2 * (q11EdgeS004G024082P06LogY ^ 2)) = N3.frac (237544789630159285134156938886539254910464603215300799608257794129) (1131570408579145397864149913055193841949626471905130464487040217898045521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1131570408579145397864149913055193841949626471905130464487040217898045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1131570408579145397864149913055193841949626471905130464487040217898045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237544789630159285134156938886539254910464603215300799608257794129 : Int) * 1131570408579145397864149913055193841949626471905130464487040217898045521 = (237544789630159285134156938886539254910464603215300799608257794129 : Int) * 1131570408579145397864149913055193841949626471905130464487040217898045521 := rfl
  have hBridge19 : (q11EdgeS004G024082P06LogP2 * (q11EdgeS004G024082P06LogY ^ 2)) = q11EdgeS004G024082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 2 q11EdgeS004G024082P06LogP2 q11EdgeS004G024082P06LogP3 q11EdgeS004G024082P06LogP2_exact hBridge19
theorem q11EdgeS004G024082P06LogP4_exact : (q11EdgeS004G024082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P06LogP4 := by
  have hBridge1 : q11EdgeS004G024082P06LogP4 = N3.frac (1471162609717460085338023051429130736567060878153569960083753708814612482281660376807361) (1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561) := rfl
  have hBridge2 : q11EdgeS004G024082P06LogP3 = N3.frac (237544789630159285134156938886539254910464603215300799608257794129) (1131570408579145397864149913055193841949626471905130464487040217898045521) := rfl
  have hBridge3 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt4 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge8 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge10 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge9.trans hBridge8
  have hInt11 : (1131570408579145397864149913055193841949626471905130464487040217898045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (237544789630159285134156938886539254910464603215300799608257794129 : Int) * (6193200920163131933809 : Int) * (1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561 : Int) = (1471162609717460085338023051429130736567060878153569960083753708814612482281660376807361 : Int) * 1131570408579145397864149913055193841949626471905130464487040217898045521 * 1042062723354408953136241 := rfl
  have hBridge15 : (q11EdgeS004G024082P06LogP3 * (q11EdgeS004G024082P06LogY ^ 2)) = N3.frac (1471162609717460085338023051429130736567060878153569960083753708814612482281660376807361) (1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1471162609717460085338023051429130736567060878153569960083753708814612482281660376807361 : Int) * 1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561 = (1471162609717460085338023051429130736567060878153569960083753708814612482281660376807361 : Int) * 1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561 := rfl
  have hBridge19 : (q11EdgeS004G024082P06LogP3 * (q11EdgeS004G024082P06LogY ^ 2)) = q11EdgeS004G024082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 3 q11EdgeS004G024082P06LogP3 q11EdgeS004G024082P06LogP4 q11EdgeS004G024082P06LogP3_exact hBridge19
theorem q11EdgeS004G024082P06LogP5_exact : (q11EdgeS004G024082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P06LogP5 := by
  have hBridge1 : q11EdgeS004G024082P06LogP5 = N3.frac (9111205628211768342049427271925061660324052230448762569139688335349503816832866368082451813856076413395968049) (1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201) := rfl
  have hBridge2 : q11EdgeS004G024082P06LogP4 = N3.frac (1471162609717460085338023051429130736567060878153569960083753708814612482281660376807361) (1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561) := rfl
  have hBridge3 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt4 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge8 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge10 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge9.trans hBridge8
  have hInt11 : (1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1471162609717460085338023051429130736567060878153569960083753708814612482281660376807361 : Int) * (6193200920163131933809 : Int) * (1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201 : Int) = (9111205628211768342049427271925061660324052230448762569139688335349503816832866368082451813856076413395968049 : Int) * 1179167341631245498215717864605541699306201319188310510363660191079433137297530703170597132826561 * 1042062723354408953136241 := rfl
  have hBridge15 : (q11EdgeS004G024082P06LogP4 * (q11EdgeS004G024082P06LogY ^ 2)) = N3.frac (9111205628211768342049427271925061660324052230448762569139688335349503816832866368082451813856076413395968049) (1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9111205628211768342049427271925061660324052230448762569139688335349503816832866368082451813856076413395968049 : Int) * 1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201 = (9111205628211768342049427271925061660324052230448762569139688335349503816832866368082451813856076413395968049 : Int) * 1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201 := rfl
  have hBridge19 : (q11EdgeS004G024082P06LogP4 * (q11EdgeS004G024082P06LogY ^ 2)) = q11EdgeS004G024082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 4 q11EdgeS004G024082P06LogP4 q11EdgeS004G024082P06LogP5 q11EdgeS004G024082P06LogP4_exact hBridge19
theorem q11EdgeS004G024082P06LogP6_exact : (q11EdgeS004G024082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P06LogP6 := by
  have hBridge1 : q11EdgeS004G024082P06LogP6 = N3.frac (56427527080436630244269018122169430886905686374523555286005707756794667983549944128573871225802889950586611091879962260676946868641) (1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441) := rfl
  have hBridge2 : q11EdgeS004G024082P06LogP5 = N3.frac (9111205628211768342049427271925061660324052230448762569139688335349503816832866368082451813856076413395968049) (1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201) := rfl
  have hBridge3 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hInt4 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge8 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge10 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge9.trans hBridge8
  have hInt11 : (1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9111205628211768342049427271925061660324052230448762569139688335349503816832866368082451813856076413395968049 : Int) * (6193200920163131933809 : Int) * (1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441 : Int) = (56427527080436630244269018122169430886905686374523555286005707756794667983549944128573871225802889950586611091879962260676946868641 : Int) * 1228766331310834408872136566290374558529720766700238242794999570707349474159394971838033337823836833146131738574056497201 * 1042062723354408953136241 := rfl
  have hBridge15 : (q11EdgeS004G024082P06LogP5 * (q11EdgeS004G024082P06LogY ^ 2)) = N3.frac (56427527080436630244269018122169430886905686374523555286005707756794667983549944128573871225802889950586611091879962260676946868641) (1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56427527080436630244269018122169430886905686374523555286005707756794667983549944128573871225802889950586611091879962260676946868641 : Int) * 1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441 = (56427527080436630244269018122169430886905686374523555286005707756794667983549944128573871225802889950586611091879962260676946868641 : Int) * 1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441 := rfl
  have hBridge19 : (q11EdgeS004G024082P06LogP5 * (q11EdgeS004G024082P06LogY ^ 2)) = q11EdgeS004G024082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06LogY ^ 2) 5 q11EdgeS004G024082P06LogP5 q11EdgeS004G024082P06LogP6 q11EdgeS004G024082P06LogP5_exact hBridge19
def q11EdgeS004G024082P06LogPositive : QI := ⟨((592258711217 : Rat) / 1099511627776), ((592258711219 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082P06LogPositive_exact : logPos q11EdgeS004G024082P06LogArgument q11EdgeS004G024082P06LogK = q11EdgeS004G024082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082P06LogArgument q11EdgeS004G024082P06LogK q11EdgeS004G024082P06LogDown q11EdgeS004G024082P06LogUp q11EdgeS004G024082P06LogY q11EdgeS004G024082P06LogH0 q11EdgeS004G024082P06LogP6 q11EdgeS004G024082P06LogPositive
    q11EdgeS004G024082P06LogDown_exact q11EdgeS004G024082P06LogUp_exact q11EdgeS004G024082P06LogY_exact q11EdgeS004G024082P06LogH0_exact q11EdgeS004G024082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P06LogDown = N3.frac (471058921191) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082P06LogUp = N3.frac (942117842383) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082P06LogY = N3.frac (-78696892697) (1020814735079) := rfl
  have hBridge7 : q11EdgeS004G024082P06LogH0 = N3.frac (4266140301412904747361340365759504765447859617290963468685388049292708246609206035373974701805343604433383139377359144115628) (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465) := rfl
  have hBridge8 : q11EdgeS004G024082P06LogP6 = N3.frac (56427527080436630244269018122169430886905686374523555286005707756794667983549944128573871225802889950586611091879962260676946868641) (1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (471058921191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471058921190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1020814735079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020814735078 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-78696892697 : Int) * 1 < (0 : Int) * 1020814735079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78696892696 rfl
  have hBridge16 : q11EdgeS004G024082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082P06LogY) = N3.frac (78696892697) (1020814735079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-78696892697) (1020814735079))
  have hInt18 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-78696892697 : Int) * (4266140301412904747361340365759504765447859617290963468685388049292708246609206035373974701805343604433383139377359144115628 : Int) * (4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 : Int) = (-335731985530638602394177296650270479434310361450266437922880902966994407627931701458190473374367697819309166404269027955699335676768716 : Int) * 1020814735079 * 4257675337992041226741953202196147845305482456616325511284673512500965927962303577418785515559594626851346474159105762801465 := rfl
  have hBridge22 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0) = N3.frac (-335731985530638602394177296650270479434310361450266437922880902966994407627931701458190473374367697819309166404269027955699335676768716) (4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-335731985530638602394177296650270479434310361450266437922880902966994407627931701458190473374367697819309166404269027955699335676768716 : Int) * (4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 : Int) = (-671463971061277204788354593300540958868620722900532875845761805933988815255863402916380946748735395638618332808538055911398671353537432 : Int) * 1 * 4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) = N3.frac (-671463971061277204788354593300540958868620722900532875845761805933988815255863402916380946748735395638618332808538055911398671353537432) (4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1307103850190399131549096675303156265650751318311769931687549188131900853153868982699160336360476027185726759273515781620158896391647315003795825402897888839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78696892697 : Int) * (56427527080436630244269018122169430886905686374523555286005707756794667983549944128573871225802889950586611091879962260676946868641 : Int) * (1307103850190399131549096675303156265650751318311769931687549188131900853153868982699160336360476027185726759273515781620158896391647315003795825402897888839 : Int) = (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777 : Int) * 1020814735079 * 1280451589571974052640326283245284943182539197771620464572928770890674379081631993440721061769018315851381506871819050081879148653921871788161441 := rfl
  have hBridge32 : ((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) = N3.frac (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777) (1307103850190399131549096675303156265650751318311769931687549188131900853153868982699160336360476027185726759273515781620158896391647315003795825402897888839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1020814735079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-78696892697 : Int) * (-78696892697 : Int) * (1042062723354408953136241 : Int) = (6193200920163131933809 : Int) * 1020814735079 * 1020814735079 := rfl
  have hBridge37 : (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) = N3.frac (6193200920163131933809) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082P06LogY ^ 2) = (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogY) := pow_two q11EdgeS004G024082P06LogY
  have hBridge39 : (q11EdgeS004G024082P06LogY ^ 2) = N3.frac (6193200920163131933809) (1042062723354408953136241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1042062723354408953136241 - (6193200920163131933809 : Int) * 1) * (1042062723354408953136241 : Int) = (1035869522434245821202432 : Int) * 1 * 1042062723354408953136241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2)) = N3.frac (1035869522434245821202432) (1042062723354408953136241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1307103850190399131549096675303156265650751318311769931687549188131900853153868982699160336360476027185726759273515781620158896391647315003795825402897888839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1042062723354408953136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1299335453349861958755855750326083287358060414891850862091511557148044608384899853448774208853223278312966419399474048242895740657620926013351807561108553728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1035869522434245821202432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777 : Int) * 1042062723354408953136241 * (1299335453349861958755855750326083287358060414891850862091511557148044608384899853448774208853223278312966419399474048242895740657620926013351807561108553728 : Int) = (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777 : Int) * 1307103850190399131549096675303156265650751318311769931687549188131900853153868982699160336360476027185726759273515781620158896391647315003795825402897888839 * (1035869522434245821202432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))) = N3.frac (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777) (1299335453349861958755855750326083287358060414891850862091511557148044608384899853448774208853223278312966419399474048242895740657620926013351807561108553728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1299335453349861958755855750326083287358060414891850862091511557148044608384899853448774208853223278312966419399474048242895740657620926013351807561108553728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (649667726674930979377927875163041643679030207445925431045755778574022304192449926724387104426611639156483209699737024121447870328810463006675903780554276864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777 : Int) * (649667726674930979377927875163041643679030207445925431045755778574022304192449926724387104426611639156483209699737024121447870328810463006675903780554276864 : Int) = (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777 : Int) * 1 * 1299335453349861958755855750326083287358060414891850862091511557148044608384899853448774208853223278312966419399474048242895740657620926013351807561108553728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2)))) = N3.frac (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777) (649667726674930979377927875163041643679030207445925431045755778574022304192449926724387104426611639156483209699737024121447870328810463006675903780554276864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G024082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G024082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((942117842383 : Int) * 549755813888 - (471058921191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G024082P06LogUp - q11EdgeS004G024082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (942117842382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (471058921191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (942117842382 : Int) = (1 : Int) * 1099511627776 * (471058921191 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082P06LogUp - q11EdgeS004G024082P06LogDown) / q11EdgeS004G024082P06LogDown) = N3.frac (1) (942117842382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (649667726674930979377927875163041643679030207445925431045755778574022304192449926724387104426611639156483209699737024121447870328810463006675903780554276864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-671463971061277204788354593300540958868620722900532875845761805933988815255863402916380946748735395638618332808538055911398671353537432 : Int) * 649667726674930979377927875163041643679030207445925431045755778574022304192449926724387104426611639156483209699737024121447870328810463006675903780554276864 - (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777 : Int) * 4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735) * (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 : Int) = (-115924843839179708034215486044990269625458627094693625896846579113543881128419142852314584061480026420779591207952250512321165490996579291469300519710713306539 : Int) * 4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 * 649667726674930979377927875163041643679030207445925431045755778574022304192449926724387104426611639156483209699737024121447870328810463006675903780554276864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))))) = N3.frac (-115924843839179708034215486044990269625458627094693625896846579113543881128419142852314584061480026420779591207952250512321165490996579291469300519710713306539) (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-115924843839179708034215486044990269625458627094693625896846579113543881128419142852314584061480026420779591207952250512321165490996579291469300519710713306539 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920) * (71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 : Int) = (38546503918494520029652338787734655871120929984223282157304898950141563549090377058212915483535389184449234609278574380103774491556882752395557057926913565729422522455531589 : Int) * 750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))))) + ((q11EdgeS004G024082P06LogK : Rat) * L2.lo)) = N3.frac (38546503918494520029652338787734655871120929984223282157304898950141563549090377058212915483535389184449234609278574380103774491556882752395557057926913565729422522455531589) (71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (649667726674930979377927875163041643679030207445925431045755778574022304192449926724387104426611639156483209699737024121447870328810463006675903780554276864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-671463971061277204788354593300540958868620722900532875845761805933988815255863402916380946748735395638618332808538055911398671353537432 : Int) * 649667726674930979377927875163041643679030207445925431045755778574022304192449926724387104426611639156483209699737024121447870328810463006675903780554276864 + (4440671043806183178241503818361916139360374342975015184841738329066010558963171314226723115494905888113814165302547398032903230303010931214777 : Int) * 4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735) * (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 : Int) = (-115924843839169450084104293761848531751638211068411703432114306828466896712879000367923379135744162690382797975350707601599316606507123285007300564459607171669 : Int) * 4346297722204737348687033128394876383699832747777076437548493216616681928484444324681331502703890021445889110933168268549719706848090735 * 649667726674930979377927875163041643679030207445925431045755778574022304192449926724387104426611639156483209699737024121447870328810463006675903780554276864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))))) = N3.frac (-115924843839169450084104293761848531751638211068411703432114306828466896712879000367923379135744162690382797975350707601599316606507123285007300564459607171669) (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (942117842382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-115924843839169450084104293761848531751638211068411703432114306828466896712879000367923379135744162690382797975350707601599316606507123285007300564459607171669 : Int) * 942117842382 + (1 : Int) * 750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920) * (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 : Int) = (-115924843838372982603547551791549628036407296378621686189133086135229010215622616681486050102389960048213294264882832087355029726290120981396452268060008129109 : Int) * 750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 * 942117842382 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))))) + ((q11EdgeS004G024082P06LogUp - q11EdgeS004G024082P06LogDown) / q11EdgeS004G024082P06LogDown)) = N3.frac (-115924843838372982603547551791549628036407296378621686189133086135229010215622616681486050102389960048213294264882832087355029726290120981396452268060008129109) (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-115924843838372982603547551791549628036407296378621686189133086135229010215622616681486050102389960048213294264882832087355029726290120981396452268060008129109 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920) * (71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 : Int) = (38546503918571455362085877270186112596263679523778379051203173645339137667290142654133624113184775212541901621367555519114382580232348772305713359604663319891515748780236731 : Int) * 750366224309545281181506695813313098449279889600043872857847924252995761342279665366667105612736443225738107203196262860272290229776084772710668866540189777920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))))) + ((q11EdgeS004G024082P06LogUp - q11EdgeS004G024082P06LogDown) / q11EdgeS004G024082P06LogDown)) + ((q11EdgeS004G024082P06LogK : Rat) * L2.hi)) = N3.frac (38546503918571455362085877270186112596263679523778379051203173645339137667290142654133624113184775212541901621367555519114382580232348772305713359604663319891515748780236731) (71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (592258711217 : Int) * 71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 ≤ (38546503918494520029652338787734655871120929984223282157304898950141563549090377058212915483535389184449234609278574380103774491556882752395557057926913565729422522455531589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10168453473229516194955628082179740386945967965424865622211448110209941172050445453739704638633284923010138479988947793226436837578930824660272175429662441557449996777816064 rfl
  have hInt115 : (38546503918494520029652338787734655871120929984223282157304898950141563549090377058212915483535389184449234609278574380103774491556882752395557057926913565729422522455531589 : Int) * 1099511627776 < ((592258711217 : Int)+1) * 71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61392046129044928497799755963737112416215642599764865294560242664039685115627287525716920881380185080665141824270949711606049336983150013801667528181729558442550003222183935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))))) + ((q11EdgeS004G024082P06LogK : Rat) * L2.lo))) = N3.frac (592258711217) 1099511627776 := root129_rdn_cert (592258711217 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((592258711219 : Int)-1) * 71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 < (38546503918571455362085877270186112596263679523778379051203173645339137667290142654133624113184775212541901621367555519114382580232348772305713359604663319891515748780236731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23199246468442655677938238800389659784283442047728706980114725964192411996793723287489847025779385950428780482645283999547746009808830518485084471365224673297574600435040255 rfl
  have hInt119 : (38546503918571455362085877270186112596263679523778379051203173645339137667290142654133624113184775212541901621367555519114382580232348772305713359604663319891515748780236731 : Int) * 1099511627776 ≤ (592258711219 : Int) * 71560499602274444692755384045916852803161610565189730916771690774249626287677732979456625520013470003675280304259897504832486174562080838461939703611392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48361253133831789014817145245527193018878168517461023936656964810057214290884009691966778494234084053246499821614613505284740164753250319976855232246167326702425399564959744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))))) + ((q11EdgeS004G024082P06LogUp - q11EdgeS004G024082P06LogDown) / q11EdgeS004G024082P06LogDown)) + ((q11EdgeS004G024082P06LogK : Rat) * L2.hi))) = N3.frac (592258711219) 1099511627776 := root129_rup_cert (592258711219 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082P06LogPositive.lo = N3.frac (592258711217) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G024082P06LogPositive.hi = N3.frac (592258711219) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (592258711217 : Int) * 1099511627776 = (592258711217 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))))) + ((q11EdgeS004G024082P06LogK : Rat) * L2.lo))) = q11EdgeS004G024082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (592258711219 : Int) * 1099511627776 = (592258711219 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082P06LogY * q11EdgeS004G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P06LogY) * q11EdgeS004G024082P06LogP6) / ((1 : Rat) - (q11EdgeS004G024082P06LogY ^ 2))))) + ((q11EdgeS004G024082P06LogUp - q11EdgeS004G024082P06LogDown) / q11EdgeS004G024082P06LogDown)) + ((q11EdgeS004G024082P06LogK : Rat) * L2.hi))) = q11EdgeS004G024082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082P06LogValue : QI := ⟨((592258711217 : Rat) / 1099511627776), ((592258711219 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082P06LogValue_exact : logI q11EdgeS004G024082P06LogArgument = q11EdgeS004G024082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082P06LogArgument q11EdgeS004G024082P06LogK q11EdgeS004G024082P06LogPositive q11EdgeS004G024082P06LogValue q11EdgeS004G024082P06LogK_exact q11EdgeS004G024082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P06LogArgument = N3.frac (59411098418455242373375248825265190604441601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (59411098418455242373375248825265190604441601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59411098418455242373375248825265190604441600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P06LogPositive.lo = N3.frac (592258711217) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082P06LogPositive.hi = N3.frac (592258711219) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G024082P06LogValue.lo = N3.frac (592258711217) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082P06LogValue.hi = N3.frac (592258711219) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (592258711217 : Int) * 1099511627776 = (592258711217 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082P06LogPositive.lo = q11EdgeS004G024082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (592258711219 : Int) * 1099511627776 = (592258711219 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G024082P06LogPositive.hi = q11EdgeS004G024082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082P06AtanMagnitude : Rat := ((6010649055371643880449 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082P06AtanReduced : Rat := ((4825266453950000000000 : Rat) / 6010649055371643880449)
def q11EdgeS004G024082P06AtanRatio : Rat := ((1269118649685068358653 : Rat) / 38518395583336575521796)
def q11EdgeS004G024082P06AtanDown : Rat := ((9056781125 : Rat) / 274877906944)
def q11EdgeS004G024082P06AtanUp : Rat := ((36227124501 : Rat) / 1099511627776)
def q11EdgeS004G024082P06AtanIndex : Nat := 3
theorem q11EdgeS004G024082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082P06AtanArgument = q11EdgeS004G024082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082P06AtanArgument = N3.frac (6010649055371643880449) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (6010649055371643880449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6010649055371643880449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082P06AtanMagnitude = N3.frac (6010649055371643880449) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6010649055371643880449 : Int) * 4825266453950000000000 = (6010649055371643880449 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082P06AtanArgument = q11EdgeS004G024082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082P06AtanMagnitude = q11EdgeS004G024082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G024082P06AtanMagnitude = N3.frac (6010649055371643880449) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (1 : Int) * 4825266453950000000000 < (6010649055371643880449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185382601421643880448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6010649055371643880449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6010649055371643880449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4825266453950000000000 * (6010649055371643880449 : Int) = (4825266453950000000000 : Int) * 1 * (6010649055371643880449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082P06AtanMagnitude) = N3.frac (4825266453950000000000) (6010649055371643880449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082P06AtanReduced = N3.frac (4825266453950000000000) (6010649055371643880449) := rfl
  have hInt14 : (6010649055371643880449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6010649055371643880449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4825266453950000000000 : Int) * 6010649055371643880449 = (4825266453950000000000 : Int) * 6010649055371643880449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082P06AtanMagnitude) = q11EdgeS004G024082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082P06AtanIndex_exact : atIdx q11EdgeS004G024082P06AtanReduced = q11EdgeS004G024082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G024082P06AtanReduced = N3.frac (4825266453950000000000) (6010649055371643880449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6010649055371643880449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6010649055371643880448 rfl
  have hInt12 : (1 : Int) * 6010649055371643880449 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32591482576228356119551 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (6010649055371643880449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6010649055371643880448 rfl
  have hInt24 : (3 : Int) * 6010649055371643880449 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20570184465485068358653 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (6010649055371643880449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6010649055371643880448 rfl
  have hInt36 : (5 : Int) * 6010649055371643880449 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8548886354741780597755 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G024082P06AtanIndex]
theorem q11EdgeS004G024082P06AtanRatio_exact : (q11EdgeS004G024082P06AtanReduced - (q11EdgeS004G024082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082P06AtanReduced * ((q11EdgeS004G024082P06AtanIndex : Rat) / 4)) = q11EdgeS004G024082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G024082P06AtanReduced = N3.frac (4825266453950000000000) (6010649055371643880449) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G024082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G024082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G024082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6010649055371643880449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24042596221486575521796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4825266453950000000000 : Int) * 4 - (3 : Int) * 6010649055371643880449) * (24042596221486575521796 : Int) = (1269118649685068358653 : Int) * 6010649055371643880449 * 4 := rfl
  have hBridge16 : (q11EdgeS004G024082P06AtanReduced - ((q11EdgeS004G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1269118649685068358653) (24042596221486575521796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6010649055371643880449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2003549685123881293483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4825266453950000000000 : Int) * (3 : Int) * (2003549685123881293483 : Int) = (1206316613487500000000 : Int) * 6010649055371643880449 * 4 := rfl
  have hBridge22 : (q11EdgeS004G024082P06AtanReduced * ((q11EdgeS004G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1206316613487500000000) (2003549685123881293483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2003549685123881293483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2003549685123881293483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2003549685123881293483 + (1206316613487500000000 : Int) * 1) * (2003549685123881293483 : Int) = (3209866298611381293483 : Int) * 1 * 2003549685123881293483 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082P06AtanReduced * ((q11EdgeS004G024082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3209866298611381293483) (2003549685123881293483) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24042596221486575521796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2003549685123881293483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38518395583336575521796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3209866298611381293483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1269118649685068358653 : Int) * 2003549685123881293483 * (38518395583336575521796 : Int) = (1269118649685068358653 : Int) * 24042596221486575521796 * (3209866298611381293483 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P06AtanReduced - ((q11EdgeS004G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P06AtanReduced * ((q11EdgeS004G024082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1269118649685068358653) (38518395583336575521796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082P06AtanRatio = N3.frac (1269118649685068358653) (38518395583336575521796) := rfl
  have hInt35 : (38518395583336575521796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38518395583336575521796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1269118649685068358653 : Int) * 38518395583336575521796 = (1269118649685068358653 : Int) * 38518395583336575521796 := rfl
  have hBridge38 : ((q11EdgeS004G024082P06AtanReduced - ((q11EdgeS004G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P06AtanReduced * ((q11EdgeS004G024082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082P06AtanDown_exact : rdn q11EdgeS004G024082P06AtanRatio = q11EdgeS004G024082P06AtanDown := by
  have hBridge1 : q11EdgeS004G024082P06AtanRatio = N3.frac (1269118649685068358653) (38518395583336575521796) := rfl
  have hInt2 : 0 < (38518395583336575521796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36227124500 : Int) * 38518395583336575521796 ≤ (1269118649685068358653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18324373952636449143728 rfl
  have hInt4 : (1269118649685068358653 : Int) * 1099511627776 < ((36227124500 : Int)+1) * 38518395583336575521796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20194021630700126378067 rfl
  have hBridge5 : (rdn q11EdgeS004G024082P06AtanRatio) = N3.frac (36227124500) 1099511627776 := root129_rdn_cert (36227124500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36227124500 : Int) * 274877906944 = (9056781125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082P06AtanRatio) = q11EdgeS004G024082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082P06AtanUp_exact : rup q11EdgeS004G024082P06AtanRatio = q11EdgeS004G024082P06AtanUp := by
  have hBridge1 : q11EdgeS004G024082P06AtanRatio = N3.frac (1269118649685068358653) (38518395583336575521796) := rfl
  have hInt2 : 0 < (38518395583336575521796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36227124501 : Int)-1) * 38518395583336575521796 < (1269118649685068358653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18324373952636449143727 rfl
  have hInt4 : (1269118649685068358653 : Int) * 1099511627776 ≤ (36227124501 : Int) * 38518395583336575521796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20194021630700126378068 rfl
  have hBridge5 : (rup q11EdgeS004G024082P06AtanRatio) = N3.frac (36227124501) 1099511627776 := root129_rup_cert (36227124501 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P06AtanUp = N3.frac (36227124501) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36227124501 : Int) * 1099511627776 = (36227124501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082P06AtanRatio) = q11EdgeS004G024082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082P06AtanH0 : Rat := ((243711748055840542086132761953081702867191930893948082904094903128362904803244150160635295278098284205469828000132799 : Rat) / (99 * 2 ^ 380))
def q11EdgeS004G024082P06AtanH1 : Rat := ((1074854967624741880349207213969358662897312420546955295999935156339655025566933358493018130153 : Rat) / (99 * 2 ^ 304))
def q11EdgeS004G024082P06AtanH2 : Rat := ((42671469257733622180101031397789326464810891892215824214640754924055019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G024082P06AtanH3 : Rat := ((564713290730071872036457575175026678921988022479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G024082P06AtanH4 : Rat := ((830398273425942151219871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G024082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P06AtanP1 : Rat := ((82025284346156265625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G024082P06AtanP2 : Rat := ((6728147272067788112364285231445556640625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G024082P06AtanP3 : Rat := ((551878193114175921442520812396116379324884269718170166015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G024082P06AtanP4 : Rat := ((45267965714633218790560185528538534016556214610763405268705844938755035400390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G024082P06AtanP5 : Rat := ((3713117759514842691347805170184956182017750004495948946520616541785009345756844617426395416259765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G024082P06AtanP6 : Rat := ((304569540034967651432652819657370099108853659681303608208999031463242717705259981421185205166708328761160373687744140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G024082P06AtanH6_exact : hsum (-q11EdgeS004G024082P06AtanDown ^ 2) 6 0 = q11EdgeS004G024082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge8 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (-82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082P06AtanH5_exact : hsum (-q11EdgeS004G024082P06AtanDown ^ 2) 5 1 = q11EdgeS004G024082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge8 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (-82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-82025284346156265625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH6)) = q11EdgeS004G024082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P06AtanDown ^ 2) 5 0 q11EdgeS004G024082P06AtanH6 q11EdgeS004G024082P06AtanH5 q11EdgeS004G024082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e4ac2e6d8d82da7 : q11EdgeS004G024082P06AtanH4 = N3.frac (830398273425942151219871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanH4_exact : hsum (-q11EdgeS004G024082P06AtanDown ^ 2) 4 2 = q11EdgeS004G024082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge8 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (-82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P06AtanH4 = N3.frac (830398273425942151219871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7e4ac2e6d8d82da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-82025284346156265625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-82025284346156265625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH5) = N3.frac (-82025284346156265625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-82025284346156265625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830398273425942151219871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH5)) = N3.frac (830398273425942151219871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830398273425942151219871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830398273425942151219871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH5)) = q11EdgeS004G024082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P06AtanDown ^ 2) 4 1 q11EdgeS004G024082P06AtanH5 q11EdgeS004G024082P06AtanH4 q11EdgeS004G024082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6492d15a7c758b84 : q11EdgeS004G024082P06AtanH3 = N3.frac (564713290730071872036457575175026678921988022479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanH3_exact : hsum (-q11EdgeS004G024082P06AtanDown ^ 2) 3 3 = q11EdgeS004G024082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge8 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (-82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P06AtanH3 = N3.frac (564713290730071872036457575175026678921988022479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6492d15a7c758b84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P06AtanH4 = N3.frac (830398273425942151219871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7e4ac2e6d8d82da7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-82025284346156265625 : Int) * (830398273425942151219871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-68113654498320123231952675281913583654234375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH4) = N3.frac (-68113654498320123231952675281913583654234375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-68113654498320123231952675281913583654234375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564713290730071872036457575175026678921988022479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH4)) = N3.frac (564713290730071872036457575175026678921988022479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564713290730071872036457575175026678921988022479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564713290730071872036457575175026678921988022479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH4)) = q11EdgeS004G024082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P06AtanDown ^ 2) 3 2 q11EdgeS004G024082P06AtanH4 q11EdgeS004G024082P06AtanH3 q11EdgeS004G024082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6a2c380dec7363d8 : q11EdgeS004G024082P06AtanH2 = N3.frac (42671469257733622180101031397789326464810891892215824214640754924055019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanH2_exact : hsum (-q11EdgeS004G024082P06AtanDown ^ 2) 2 4 = q11EdgeS004G024082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge8 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (-82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P06AtanH2 = N3.frac (42671469257733622180101031397789326464810891892215824214640754924055019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a2c380dec7363d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P06AtanH3 = N3.frac (564713290730071872036457575175026678921988022479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6492d15a7c758b84
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-82025284346156265625 : Int) * (564713290730071872036457575175026678921988022479 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-6617252606598250930304100009953704446068974617688519085472742140625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH3) = N3.frac (-6617252606598250930304100009953704446068974617688519085472742140625) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-6617252606598250930304100009953704446068974617688519085472742140625 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42671469257733622180101031397789326464810891892215824214640754924055019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH3)) = N3.frac (42671469257733622180101031397789326464810891892215824214640754924055019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42671469257733622180101031397789326464810891892215824214640754924055019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42671469257733622180101031397789326464810891892215824214640754924055019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH3)) = q11EdgeS004G024082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P06AtanDown ^ 2) 2 3 q11EdgeS004G024082P06AtanH3 q11EdgeS004G024082P06AtanH2 q11EdgeS004G024082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_02dd0798c6a5a75f : q11EdgeS004G024082P06AtanH1 = N3.frac (1074854967624741880349207213969358662897312420546955295999935156339655025566933358493018130153) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanH1_exact : hsum (-q11EdgeS004G024082P06AtanDown ^ 2) 1 5 = q11EdgeS004G024082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge8 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (-82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P06AtanH1 = N3.frac (1074854967624741880349207213969358662897312420546955295999935156339655025566933358493018130153) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_02dd0798c6a5a75f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P06AtanH2 = N3.frac (42671469257733622180101031397789326464810891892215824214640754924055019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a2c380dec7363d8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-82025284346156265625 : Int) * (42671469257733622180101031397789326464810891892215824214640754924055019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-700027879866773200532109510793006137862891308659044335947000919458300708108422371815684375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH2) = N3.frac (-700027879866773200532109510793006137862891308659044335947000919458300708108422371815684375) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-700027879866773200532109510793006137862891308659044335947000919458300708108422371815684375 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1074854967624741880349207213969358662897312420546955295999935156339655025566933358493018130153 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH2)) = N3.frac (1074854967624741880349207213969358662897312420546955295999935156339655025566933358493018130153) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1074854967624741880349207213969358662897312420546955295999935156339655025566933358493018130153 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1074854967624741880349207213969358662897312420546955295999935156339655025566933358493018130153 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH2)) = q11EdgeS004G024082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P06AtanDown ^ 2) 1 4 q11EdgeS004G024082P06AtanH2 q11EdgeS004G024082P06AtanH1 q11EdgeS004G024082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e3113781dd73872 : q11EdgeS004G024082P06AtanH0 = N3.frac (243711748055840542086132761953081702867191930893948082904094903128362904803244150160635295278098284205469828000132799) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanH0_exact : hsum (-q11EdgeS004G024082P06AtanDown ^ 2) 0 6 = q11EdgeS004G024082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge8 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (-82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P06AtanH0 = N3.frac (243711748055840542086132761953081702867191930893948082904094903128362904803244150160635295278098284205469828000132799) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2e3113781dd73872
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P06AtanH1 = N3.frac (1074854967624741880349207213969358662897312420546955295999935156339655025566933358493018130153) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_02dd0798c6a5a75f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-82025284346156265625 : Int) * (1074854967624741880349207213969358662897312420546955295999935156339655025566933358493018130153 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-88165284350298039843798666556907551738955842056868353835162310407498657894840497490477174002131322021182689890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH1) = N3.frac (-88165284350298039843798666556907551738955842056868353835162310407498657894840497490477174002131322021182689890625) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-88165284350298039843798666556907551738955842056868353835162310407498657894840497490477174002131322021182689890625 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243711748055840542086132761953081702867191930893948082904094903128362904803244150160635295278098284205469828000132799 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH1)) = N3.frac (243711748055840542086132761953081702867191930893948082904094903128362904803244150160635295278098284205469828000132799) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243711748055840542086132761953081702867191930893948082904094903128362904803244150160635295278098284205469828000132799 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243711748055840542086132761953081702867191930893948082904094903128362904803244150160635295278098284205469828000132799 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P06AtanDown ^ 2)) * q11EdgeS004G024082P06AtanH1)) = q11EdgeS004G024082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P06AtanDown ^ 2) 0 5 q11EdgeS004G024082P06AtanH1 q11EdgeS004G024082P06AtanH0 q11EdgeS004G024082P06AtanH1_exact hBridge33
theorem q11EdgeS004G024082P06AtanP0_exact : (q11EdgeS004G024082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3be68abc1b0b86e7 : q11EdgeS004G024082P06AtanP1 = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanP1_exact : (q11EdgeS004G024082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G024082P06AtanP1 = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3be68abc1b0b86e7
  have hBridge2 : q11EdgeS004G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge10 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (82025284346156265625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P06AtanP0 * (q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82025284346156265625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (82025284346156265625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P06AtanP0 * (q11EdgeS004G024082P06AtanDown ^ 2)) = q11EdgeS004G024082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06AtanDown ^ 2) 0 q11EdgeS004G024082P06AtanP0 q11EdgeS004G024082P06AtanP1 q11EdgeS004G024082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69b7375f280f95b0 : q11EdgeS004G024082P06AtanP2 = N3.frac (6728147272067788112364285231445556640625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanP2_exact : (q11EdgeS004G024082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G024082P06AtanP2 = N3.frac (6728147272067788112364285231445556640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_69b7375f280f95b0
  have hBridge2 : q11EdgeS004G024082P06AtanP1 = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3be68abc1b0b86e7
  have hBridge3 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge10 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82025284346156265625 : Int) * (82025284346156265625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6728147272067788112364285231445556640625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P06AtanP1 * (q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (6728147272067788112364285231445556640625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6728147272067788112364285231445556640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6728147272067788112364285231445556640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P06AtanP1 * (q11EdgeS004G024082P06AtanDown ^ 2)) = q11EdgeS004G024082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06AtanDown ^ 2) 1 q11EdgeS004G024082P06AtanP1 q11EdgeS004G024082P06AtanP2 q11EdgeS004G024082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_239a22abc875a155 : q11EdgeS004G024082P06AtanP3 = N3.frac (551878193114175921442520812396116379324884269718170166015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanP3_exact : (q11EdgeS004G024082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G024082P06AtanP3 = N3.frac (551878193114175921442520812396116379324884269718170166015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_239a22abc875a155
  have hBridge2 : q11EdgeS004G024082P06AtanP2 = N3.frac (6728147272067788112364285231445556640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_69b7375f280f95b0
  have hBridge3 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge10 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6728147272067788112364285231445556640625 : Int) * (82025284346156265625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (551878193114175921442520812396116379324884269718170166015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P06AtanP2 * (q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (551878193114175921442520812396116379324884269718170166015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551878193114175921442520812396116379324884269718170166015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (551878193114175921442520812396116379324884269718170166015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P06AtanP2 * (q11EdgeS004G024082P06AtanDown ^ 2)) = q11EdgeS004G024082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06AtanDown ^ 2) 2 q11EdgeS004G024082P06AtanP2 q11EdgeS004G024082P06AtanP3 q11EdgeS004G024082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_af8f65f7263cad61 : q11EdgeS004G024082P06AtanP4 = N3.frac (45267965714633218790560185528538534016556214610763405268705844938755035400390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanP4_exact : (q11EdgeS004G024082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G024082P06AtanP4 = N3.frac (45267965714633218790560185528538534016556214610763405268705844938755035400390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af8f65f7263cad61
  have hBridge2 : q11EdgeS004G024082P06AtanP3 = N3.frac (551878193114175921442520812396116379324884269718170166015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_239a22abc875a155
  have hBridge3 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge10 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (551878193114175921442520812396116379324884269718170166015625 : Int) * (82025284346156265625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (45267965714633218790560185528538534016556214610763405268705844938755035400390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P06AtanP3 * (q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (45267965714633218790560185528538534016556214610763405268705844938755035400390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45267965714633218790560185528538534016556214610763405268705844938755035400390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (45267965714633218790560185528538534016556214610763405268705844938755035400390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P06AtanP3 * (q11EdgeS004G024082P06AtanDown ^ 2)) = q11EdgeS004G024082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06AtanDown ^ 2) 3 q11EdgeS004G024082P06AtanP3 q11EdgeS004G024082P06AtanP4 q11EdgeS004G024082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7636f99bbc4f0864 : q11EdgeS004G024082P06AtanP5 = N3.frac (3713117759514842691347805170184956182017750004495948946520616541785009345756844617426395416259765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanP5_exact : (q11EdgeS004G024082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G024082P06AtanP5 = N3.frac (3713117759514842691347805170184956182017750004495948946520616541785009345756844617426395416259765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7636f99bbc4f0864
  have hBridge2 : q11EdgeS004G024082P06AtanP4 = N3.frac (45267965714633218790560185528538534016556214610763405268705844938755035400390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af8f65f7263cad61
  have hBridge3 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge10 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45267965714633218790560185528538534016556214610763405268705844938755035400390625 : Int) * (82025284346156265625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3713117759514842691347805170184956182017750004495948946520616541785009345756844617426395416259765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P06AtanP4 * (q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (3713117759514842691347805170184956182017750004495948946520616541785009345756844617426395416259765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3713117759514842691347805170184956182017750004495948946520616541785009345756844617426395416259765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3713117759514842691347805170184956182017750004495948946520616541785009345756844617426395416259765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P06AtanP4 * (q11EdgeS004G024082P06AtanDown ^ 2)) = q11EdgeS004G024082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06AtanDown ^ 2) 4 q11EdgeS004G024082P06AtanP4 q11EdgeS004G024082P06AtanP5 q11EdgeS004G024082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3579600d6fbce0b5 : q11EdgeS004G024082P06AtanP6 = N3.frac (304569540034967651432652819657370099108853659681303608208999031463242717705259981421185205166708328761160373687744140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanP6_exact : (q11EdgeS004G024082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G024082P06AtanP6 = N3.frac (304569540034967651432652819657370099108853659681303608208999031463242717705259981421185205166708328761160373687744140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3579600d6fbce0b5
  have hBridge2 : q11EdgeS004G024082P06AtanP5 = N3.frac (3713117759514842691347805170184956182017750004495948946520616541785009345756844617426395416259765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7636f99bbc4f0864
  have hBridge3 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9056781125 : Int) * (9056781125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82025284346156265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P06AtanDown ^ 2) = (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanDown) := pow_two q11EdgeS004G024082P06AtanDown
  have hBridge10 : (q11EdgeS004G024082P06AtanDown ^ 2) = N3.frac (82025284346156265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3713117759514842691347805170184956182017750004495948946520616541785009345756844617426395416259765625 : Int) * (82025284346156265625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (304569540034967651432652819657370099108853659681303608208999031463242717705259981421185205166708328761160373687744140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P06AtanP5 * (q11EdgeS004G024082P06AtanDown ^ 2)) = N3.frac (304569540034967651432652819657370099108853659681303608208999031463242717705259981421185205166708328761160373687744140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304569540034967651432652819657370099108853659681303608208999031463242717705259981421185205166708328761160373687744140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (304569540034967651432652819657370099108853659681303608208999031463242717705259981421185205166708328761160373687744140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P06AtanP5 * (q11EdgeS004G024082P06AtanDown ^ 2)) = q11EdgeS004G024082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P06AtanDown ^ 2) 5 q11EdgeS004G024082P06AtanP5 q11EdgeS004G024082P06AtanP6 q11EdgeS004G024082P06AtanP5_exact hBridge19
def q11EdgeS004G024082P06AtanSeries : QI := ⟨((2168070298151489953846606529021047090760206966839158660867218093340022364039677973503659723510079742145712132081135570354411579517506865077257074686625 : Rat) / (1287 * 2 ^ 494)), ((2168070298211358206435554170346661913533530318943477291652503246116271347541677052080300483505938425375645096023297558854342149353131582919288255890783 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS004G024082P06AtanShifted : QI := ⟨((21232161925515249631976539426409584250321834048584889779311241743841875908136414745957794237982165146022578376464629640139544249853097624821722595449674047710958029333 : Rat) / (613689422607421875 * 2 ^ 494)), ((21232161925543797039439028306844229092798974398289613677477369754077136032105976628421225095906595008811274056823052976841002552231395607583573982222073193827182212587 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G024082P06AtanPositive : QI := ⟨((28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333 : Rat) / (613689422607421875 * 2 ^ 494)), ((28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G024082P06AtanValue : QI := ⟨((245839462719 : Rat) / 274877906944), ((491678925439 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9963f5e4907dca68 : q11EdgeS004G024082P06AtanSeries.lo = N3.frac (2168070298151489953846606529021047090760206966839158660867218093340022364039677973503659723510079742145712132081135570354411579517506865077257074686625) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fbc329d0b7ae4a1 : q11EdgeS004G024082P06AtanSeries.hi = N3.frac (2168070298211358206435554170346661913533530318943477291652503246116271347541677052080300483505938425375645096023297558854342149353131582919288255890783) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanSeries_exact : atser q11EdgeS004G024082P06AtanRatio = q11EdgeS004G024082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082P06AtanRatio q11EdgeS004G024082P06AtanDown q11EdgeS004G024082P06AtanUp q11EdgeS004G024082P06AtanH0 q11EdgeS004G024082P06AtanP6 q11EdgeS004G024082P06AtanSeries
    q11EdgeS004G024082P06AtanDown_exact q11EdgeS004G024082P06AtanUp_exact q11EdgeS004G024082P06AtanH0_exact q11EdgeS004G024082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P06AtanDown = N3.frac (9056781125) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G024082P06AtanUp = N3.frac (36227124501) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082P06AtanH0 = N3.frac (243711748055840542086132761953081702867191930893948082904094903128362904803244150160635295278098284205469828000132799) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2e3113781dd73872
  have hBridge7 : q11EdgeS004G024082P06AtanP6 = N3.frac (304569540034967651432652819657370099108853659681303608208999031463242717705259981421185205166708328761160373687744140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3579600d6fbce0b5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9056781125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9056781125 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G024082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (9056781125 : Int) * (243711748055840542086132761953081702867191930893948082904094903128362904803244150160635295278098284205469828000132799 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (2207243959732892067575455322700788502110442261472613373975741903861660608372193457941507460283482166286984759988599231476618875 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanH0) = N3.frac (2207243959732892067575455322700788502110442261472613373975741903861660608372193457941507460283482166286984759988599231476618875) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9056781125 : Int) * (304569540034967651432652819657370099108853659681303608208999031463242717705259981421185205166708328761160373687744140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2758419661438626865480829265750898480748445145388804034221657483299577777006701912953240841283096470304371905513107776641845703125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanP6) = N3.frac (2758419661438626865480829265750898480748445145388804034221657483299577777006701912953240841283096470304371905513107776641845703125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2758419661438626865480829265750898480748445145388804034221657483299577777006701912953240841283096470304371905513107776641845703125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2758419661438626865480829265750898480748445145388804034221657483299577777006701912953240841283096470304371905513107776641845703125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanP6) / (13 : Rat)) = N3.frac (2758419661438626865480829265750898480748445145388804034221657483299577777006701912953240841283096470304371905513107776641845703125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((2207243959732892067575455322700788502110442261472613373975741903861660608372193457941507460283482166286984759988599231476618875 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2758419661438626865480829265750898480748445145388804034221657483299577777006701912953240841283096470304371905513107776641845703125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (2168070298151489953846606529021047090760206966839158660867218093340022364039677973503659723510079742145712132081135570354411579517506865077257074686625 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanH0) - ((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanP6) / (13 : Rat))) = N3.frac (2168070298151489953846606529021047090760206966839158660867218093340022364039677973503659723510079742145712132081135570354411579517506865077257074686625) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((2207243959732892067575455322700788502110442261472613373975741903861660608372193457941507460283482166286984759988599231476618875 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2758419661438626865480829265750898480748445145388804034221657483299577777006701912953240841283096470304371905513107776641845703125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (2168070298151489954392773621985895210125411161457836560055410232127005562815566155196976123357406720910453818655188671474677216809102204852342523905375 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanH0) + ((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanP6) / (13 : Rat))) = N3.frac (2168070298151489954392773621985895210125411161457836560055410232127005562815566155196976123357406720910453818655188671474677216809102204852342523905375) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36227124501 : Int) * 274877906944 - (9056781125 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G024082P06AtanUp - q11EdgeS004G024082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((2168070298151489954392773621985895210125411161457836560055410232127005562815566155196976123357406720910453818655188671474677216809102204852342523905375 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (2168070298211358206435554170346661913533530318943477291652503246116271347541677052080300483505938425375645096023297558854342149353131582919288255890783 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanH0) + ((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P06AtanUp - q11EdgeS004G024082P06AtanDown)) = N3.frac (2168070298211358206435554170346661913533530318943477291652503246116271347541677052080300483505938425375645096023297558854342149353131582919288255890783) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G024082P06AtanSeries.lo = N3.frac (2168070298151489953846606529021047090760206966839158660867218093340022364039677973503659723510079742145712132081135570354411579517506865077257074686625) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9963f5e4907dca68
  have hBridge52 : q11EdgeS004G024082P06AtanSeries.hi = N3.frac (2168070298211358206435554170346661913533530318943477291652503246116271347541677052080300483505938425375645096023297558854342149353131582919288255890783) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fbc329d0b7ae4a1
  have hInt53 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (2168070298151489953846606529021047090760206966839158660867218093340022364039677973503659723510079742145712132081135570354411579517506865077257074686625 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (2168070298151489953846606529021047090760206966839158660867218093340022364039677973503659723510079742145712132081135570354411579517506865077257074686625 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanH0) - ((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanP6) / (13 : Rat))) = q11EdgeS004G024082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (2168070298211358206435554170346661913533530318943477291652503246116271347541677052080300483505938425375645096023297558854342149353131582919288255890783 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (2168070298211358206435554170346661913533530318943477291652503246116271347541677052080300483505938425375645096023297558854342149353131582919288255890783 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanH0) + ((q11EdgeS004G024082P06AtanDown * q11EdgeS004G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P06AtanUp - q11EdgeS004G024082P06AtanDown)) = q11EdgeS004G024082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00141660653839ea : q11EdgeS004G024082P06AtanShifted.lo = N3.frac (21232161925515249631976539426409584250321834048584889779311241743841875908136414745957794237982165146022578376464629640139544249853097624821722595449674047710958029333) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05248bacdce6585e : q11EdgeS004G024082P06AtanShifted.hi = N3.frac (21232161925543797039439028306844229092798974398289613677477369754077136032105976628421225095906595008811274056823052976841002552231395607583573982222073193827182212587) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanShifted_exact : atanS q11EdgeS004G024082P06AtanReduced = q11EdgeS004G024082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082P06AtanReduced q11EdgeS004G024082P06AtanRatio q11EdgeS004G024082P06AtanIndex q11EdgeS004G024082P06AtanSeries q11EdgeS004G024082P06AtanShifted
    q11EdgeS004G024082P06AtanIndex_exact q11EdgeS004G024082P06AtanRatio_exact q11EdgeS004G024082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082P06AtanSeries.lo = N3.frac (2168070298151489953846606529021047090760206966839158660867218093340022364039677973503659723510079742145712132081135570354411579517506865077257074686625) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9963f5e4907dca68
  have hBridge9 : q11EdgeS004G024082P06AtanSeries.hi = N3.frac (2168070298211358206435554170346661913533530318943477291652503246116271347541677052080300483505938425375645096023297558854342149353131582919288255890783) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fbc329d0b7ae4a1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (2168070298151489953846606529021047090760206966839158660867218093340022364039677973503659723510079742145712132081135570354411579517506865077257074686625 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (21232161925515249631976539426409584250321834048584889779311241743841875908136414745957794237982165146022578376464629640139544249853097624821722595449674047710958029333 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G024082P06AtanSeries.lo) = N3.frac (21232161925515249631976539426409584250321834048584889779311241743841875908136414745957794237982165146022578376464629640139544249853097624821722595449674047710958029333) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (2168070298211358206435554170346661913533530318943477291652503246116271347541677052080300483505938425375645096023297558854342149353131582919288255890783 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (21232161925543797039439028306844229092798974398289613677477369754077136032105976628421225095906595008811274056823052976841002552231395607583573982222073193827182212587 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G024082P06AtanSeries.hi) = N3.frac (21232161925543797039439028306844229092798974398289613677477369754077136032105976628421225095906595008811274056823052976841002552231395607583573982222073193827182212587) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082P06AtanShifted.lo = N3.frac (21232161925515249631976539426409584250321834048584889779311241743841875908136414745957794237982165146022578376464629640139544249853097624821722595449674047710958029333) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00141660653839ea
  have hBridge21 : q11EdgeS004G024082P06AtanShifted.hi = N3.frac (21232161925543797039439028306844229092798974398289613677477369754077136032105976628421225095906595008811274056823052976841002552231395607583573982222073193827182212587) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05248bacdce6585e
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (21232161925515249631976539426409584250321834048584889779311241743841875908136414745957794237982165146022578376464629640139544249853097624821722595449674047710958029333 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (21232161925515249631976539426409584250321834048584889779311241743841875908136414745957794237982165146022578376464629640139544249853097624821722595449674047710958029333 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G024082P06AtanSeries.lo) = q11EdgeS004G024082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (21232161925543797039439028306844229092798974398289613677477369754077136032105976628421225095906595008811274056823052976841002552231395607583573982222073193827182212587 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (21232161925543797039439028306844229092798974398289613677477369754077136032105976628421225095906595008811274056823052976841002552231395607583573982222073193827182212587 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G024082P06AtanSeries.hi) = q11EdgeS004G024082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_712f749eed914e4a : q11EdgeS004G024082P06AtanPositive.lo = N3.frac (28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_296dda3fa0431188 : q11EdgeS004G024082P06AtanPositive.hi = N3.frac (28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P06AtanPositive_exact : atanP q11EdgeS004G024082P06AtanMagnitude = q11EdgeS004G024082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082P06AtanMagnitude q11EdgeS004G024082P06AtanReduced q11EdgeS004G024082P06AtanShifted q11EdgeS004G024082P06AtanPositive
    q11EdgeS004G024082P06AtanReduced_exact q11EdgeS004G024082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P06AtanMagnitude = N3.frac (6010649055371643880449) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (1 : Int) * 4825266453950000000000 < (6010649055371643880449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185382601421643880448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082P06AtanShifted.lo = N3.frac (21232161925515249631976539426409584250321834048584889779311241743841875908136414745957794237982165146022578376464629640139544249853097624821722595449674047710958029333) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00141660653839ea
  have hBridge24 : q11EdgeS004G024082P06AtanShifted.hi = N3.frac (21232161925543797039439028306844229092798974398289613677477369754077136032105976628421225095906595008811274056823052976841002552231395607583573982222073193827182212587) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05248bacdce6585e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (21232161925543797039439028306844229092798974398289613677477369754077136032105976628421225095906595008811274056823052976841002552231395607583573982222073193827182212587 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P06AtanShifted.hi) = N3.frac (28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (21232161925515249631976539426409584250321834048584889779311241743841875908136414745957794237982165146022578376464629640139544249853097624821722595449674047710958029333 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P06AtanShifted.lo) = N3.frac (28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082P06AtanPositive.lo = N3.frac (28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_712f749eed914e4a
  have hBridge46 : q11EdgeS004G024082P06AtanPositive.hi = N3.frac (28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_296dda3fa0431188
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P06AtanShifted.hi) = q11EdgeS004G024082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P06AtanShifted.lo) = q11EdgeS004G024082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082P06AtanValue_exact : atanI q11EdgeS004G024082P06AtanArgument = q11EdgeS004G024082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082P06AtanArgument q11EdgeS004G024082P06AtanMagnitude q11EdgeS004G024082P06AtanPositive q11EdgeS004G024082P06AtanValue
    q11EdgeS004G024082P06AtanMagnitude_exact q11EdgeS004G024082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P06AtanArgument = N3.frac (6010649055371643880449) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (6010649055371643880449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6010649055371643880449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P06AtanPositive.lo = N3.frac (28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_712f749eed914e4a
  have hBridge10 : q11EdgeS004G024082P06AtanPositive.hi = N3.frac (28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_296dda3fa0431188
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (983357850876 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7843033030702715957019719407627782396092803931582411159718052827557095369824807938863342122260234132975210954231042199921723657287268524169760897496433759040105873408 rfl
  have hInt13 : (28072316963437240717729828015634589921821450651313215365638055199691409259540703293683946643509628226588697688016268513877271086297471022798418417424939040212390349333 : Int) * 1099511627776 < ((983357850876 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23545173096302612181949933988808194443738803955994290958686126914926134535339554194690048148385970295795861392278725953722350910675575406995828606503566240959894126591 rfl
  have hBridge14 : (rdn q11EdgeS004G024082P06AtanPositive.lo) = N3.frac (983357850876) 1099511627776 := root129_rdn_cert (983357850876 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((983357850878 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7843033524121754463407479819193201256621289933952616953296823472932641310289200262474568674597270164402019771617724662089751726672643490317463723749155034290068652031 rfl
  have hInt17 : (28072316963465788125349257926704261404993439268000119148003341249364552894102286074859793650959879900045160319727922872722584750408317846328490177037152405984442480107 : Int) * 1099511627776 ≤ (983357850878 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23545172602883573675562173577242775583210317953624085165107356269550588594875161871078821596048934264369052574892043491554322841290200440848125780250844965709931347968 rfl
  have hBridge18 : (rup q11EdgeS004G024082P06AtanPositive.hi) = N3.frac (983357850878) 1099511627776 := root129_rup_cert (983357850878 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082P06AtanValue.lo = N3.frac (245839462719) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G024082P06AtanValue.hi = N3.frac (491678925439) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (983357850876 : Int) * 274877906944 = (245839462719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082P06AtanPositive.lo) = q11EdgeS004G024082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (983357850878 : Int) * 549755813888 = (491678925439 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082P06AtanPositive.hi) = q11EdgeS004G024082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082P06 : EV := ⟨⟨((-1780858853 : Rat) / 137438953472), ((-14246870821 : Rat) / 1099511627776)⟩, ⟨((592258711217 : Rat) / 2199023255552), ((592258711219 : Rat) / 2199023255552)⟩, ⟨((245839462719 : Rat) / 274877906944), ((491678925439 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G024082P06AtU_exact : edge q11EdgeS004G024082P06U q11EdgeS004G024082Y = q11EdgeS004G024082P06 := by
  refine q11Edge082_exact q11EdgeS004G024082P06U q11EdgeS004G024082Y q11EdgeS004G024082P06LogArgument q11EdgeS004G024082P06AtanArgument q11EdgeS004G024082P06LogValue q11EdgeS004G024082P06AtanValue q11EdgeS004G024082P06
    q11EdgeS004G024082P06LogArgument_exact q11EdgeS004G024082P06AtanArgument_exact q11EdgeS004G024082P06LogValue_exact q11EdgeS004G024082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P06U = N3.frac (6010649055371643880449) (5887976825446319005000) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (5887976825446319005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5887976825446319004999 rfl
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (6010649055371643880449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6010649055371643880449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082P06LogValue.lo = N3.frac (592258711217) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082P06LogValue.hi = N3.frac (592258711219) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (592258711217 : Int) * (2199023255552 : Int) = (592258711217 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.lo) = N3.frac (592258711217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (592258711219 : Int) * (2199023255552 : Int) = (592258711219 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.hi) = N3.frac (592258711219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082P06AtanValue.lo = N3.frac (245839462719) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G024082P06AtanValue.hi = N3.frac (491678925439) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((592258711217 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1606764544335 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1606764544335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2589559593461538890757965873152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6010649055371643880449 : Int) * (-1606764544335 : Int) * (2589559593461538890757965873152000 : Int) = (-1931539558122363512729905740041283 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1931539558122363512729905740041283) (2589559593461538890757965873152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (245839462719 : Int) * (2528866790489784073005826048 : Int) = (1853501425804816180140703125 : Int) * 1177595365089263801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082P06AtanValue.lo) = N3.frac (1853501425804816180140703125) (2528866790489784073005826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2589559593461538890757965873152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2589559593461538890757965873152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1931539558122363512729905740041283 : Int) * 2528866790489784073005826048 + (1853501425804816180140703125 : Int) * 2589559593461538890757965873152000) * (2589559593461538890757965873152000 : Int) = (-33554098098231744265825740041283 : Int) * 2589559593461538890757965873152000 * 2528866790489784073005826048 := rfl
  have hBridge57 : ((q11EdgeS004G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P06AtanValue.lo)) = N3.frac (-33554098098231744265825740041283) (2589559593461538890757965873152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((592258711219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1606764544333 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1606764544333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6010649055371643880449 : Int) * (-1606764544333 : Int) * (12947797967307694453789829365760000 : Int) = (-9657697790599796265538785412445517 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.hi) - (1 : Rat))) = N3.frac (-9657697790599796265538785412445517) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (491678925439 : Int) * (5057733580979568146011652096 : Int) = (3707002851617171839115703125 : Int) * 1177595365089263801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082P06AtanValue.hi) = N3.frac (3707002851617171839115703125) (5057733580979568146011652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9657697790599796265538785412445517 : Int) * 5057733580979568146011652096 + (3707002851617171839115703125 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (-167770490459836357402585412445517 : Int) * 12947797967307694453789829365760000 * 5057733580979568146011652096 := rfl
  have hBridge77 : ((q11EdgeS004G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P06AtanValue.hi)) = N3.frac (-167770490459836357402585412445517) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2589559593461538890757965873152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-14246870824 : Int) * 2589559593461538890757965873152000 ≤ (-33554098098231744265825740041283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554128503887173762246020947771392 rfl
  have hInt80 : (-33554098098231744265825740041283 : Int) * 1099511627776 < ((-14246870824 : Int)+1) * 2589559593461538890757965873152000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2035431089574365128511944925380607 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P06AtanValue.lo))) = N3.frac (-14246870824) 1099511627776 := root129_rdn_cert (-14246870824 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-14246870821 : Int)-1) * 12947797967307694453789829365760000 < (-167770490459836357402585412445517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11314349931486353122562184270839807 rfl
  have hInt84 : (-167770490459836357402585412445517 : Int) * 1099511627776 ≤ (-14246870821 : Int) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1633448035821341331227645094920192 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P06AtanValue.hi))) = N3.frac (-14246870821) 1099511627776 := root129_rup_cert (-14246870821 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082P06.g.lo = N3.frac (-1780858853) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-14246870824 : Int) * 137438953472 = (-1780858853 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P06AtanValue.lo))) = q11EdgeS004G024082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082P06.g.hi = N3.frac (-14246870821) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-14246870821 : Int) * 1099511627776 = (-14246870821 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P06AtanValue.hi))) = q11EdgeS004G024082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082P06.l.lo = N3.frac (592258711217) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (592258711217 : Int) * 2199023255552 = (592258711217 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.lo) = q11EdgeS004G024082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082P06.l.hi = N3.frac (592258711219) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (592258711219 : Int) * 2199023255552 = (592258711219 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P06LogValue.hi) = q11EdgeS004G024082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082P06.a.lo = N3.frac (245839462719) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (245839462719 : Int) * 274877906944 = (245839462719 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G024082P06AtanValue.lo = q11EdgeS004G024082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082P06.a.hi = N3.frac (491678925439) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (491678925439 : Int) * 549755813888 = (491678925439 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G024082P06AtanValue.hi = q11EdgeS004G024082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082P06_exact : edge (q11EdgeS004G024082X - pinnedEdge 6) q11EdgeS004G024082Y = q11EdgeS004G024082P06 := by
  rw [q11EdgeS004G024082P06U_exact]
  exact q11EdgeS004G024082P06AtU_exact

end Li2Lean.P0.Q11Data
end
