/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G001.Coordinates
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
def q11EdgeS003G001082P08U : Rat := ((5720847820843704015911 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082P08LogArgument : Rat := ((33873250991628716631633715794504348941159921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082P08AtanArgument : Rat := ((5720847820843704015911 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082P08U_exact : q11EdgeS003G001082X - pinnedEdge 8 = q11EdgeS003G001082P08U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 32 - (40 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (5720847820843704015911 : Int) * 5043673888841805445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G001082X - pinnedEdge 8) = N3.frac (5720847820843704015911) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082P08U = N3.frac (5720847820843704015911) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5720847820843704015911 : Int) * 5043673888841805445000 = (5720847820843704015911 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X - pinnedEdge 8) = q11EdgeS003G001082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082P08LogArgument_exact : q11EdgeS003G001082P08U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082P08LogArgument := by
  have hBridge1 : q11EdgeS003G001082P08U = N3.frac (5720847820843704015911) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5720847820843704015911 : Int) * (5720847820843704015911 : Int) * (25438646296984620828154076727231648025000000 : Int) = (32728099789252156961011215794504348941159921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082P08U * q11EdgeS003G001082P08U) = N3.frac (32728099789252156961011215794504348941159921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08U ^ 2) = (q11EdgeS003G001082P08U * q11EdgeS003G001082P08U) := pow_two q11EdgeS003G001082P08U
  have hBridge8 : (q11EdgeS003G001082P08U ^ 2) = N3.frac (32728099789252156961011215794504348941159921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32728099789252156961011215794504348941159921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (33873250991628716631633715794504348941159921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082P08U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (33873250991628716631633715794504348941159921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082P08LogArgument = N3.frac (33873250991628716631633715794504348941159921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33873250991628716631633715794504348941159921 : Int) * 25438646296984620828154076727231648025000000 = (33873250991628716631633715794504348941159921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082P08U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082P08AtanArgument_exact : q11EdgeS003G001082P08U / q11EdgeS003G001082Y = q11EdgeS003G001082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G001082P08U = N3.frac (5720847820843704015911) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5720847820843704015911 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (5720847820843704015911 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082P08U / q11EdgeS003G001082Y) = N3.frac (5720847820843704015911) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082P08AtanArgument = N3.frac (5720847820843704015911) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5720847820843704015911 : Int) * 1070117377850000000000 = (5720847820843704015911 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082P08U / q11EdgeS003G001082Y) = q11EdgeS003G001082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082P08LogK : Int := 0
def q11EdgeS003G001082P08LogDown : Rat := ((1464072926721 : Rat) / 1099511627776)
def q11EdgeS003G001082P08LogUp : Rat := ((732036463361 : Rat) / 549755813888)
def q11EdgeS003G001082P08LogY : Rat := ((364561298945 : Rat) / 2563584554497)
theorem q11EdgeS003G001082P08LogK_exact : logRed q11EdgeS003G001082P08LogArgument = q11EdgeS003G001082P08LogK := by
  have hBridge1 : q11EdgeS003G001082P08LogArgument = N3.frac (33873250991628716631633715794504348941159921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8277906004520180166321415954530023746481519 : Int) * 33873250991628716631633715794504348941159921 + (11022582904085575001190707191727025922170338 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082P08LogArgument.num = (33873250991628716631633715794504348941159921 : Int) ∧ q11EdgeS003G001082P08LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (-8277906004520180166321415954530023746481519) (11022582904085575001190707191727025922170338) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33873250991628716631633715794504348941159921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33873250991628716631633715794504348941159921 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33873250991628716631633715794504348941159921 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33873250991628716631633715794504348941159921 : Int) * 1 * (25438646296984620828154076727231648025000000 : Int) = (33873250991628716631633715794504348941159921 : Int) * 25438646296984620828154076727231648025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082P08LogArgument / pow2z (0 : Int)) = N3.frac (33873250991628716631633715794504348941159921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33873250991628716631633715794504348941159921 : Int) * 3 ≤ (4 : Int) * 25438646296984620828154076727231648025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134832213052333417715159525413545276520237 rfl
  have hBridge42 : (q11EdgeS003G001082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt45 : (2 : Int) * 25438646296984620828154076727231648025000000 ≤ (33873250991628716631633715794504348941159921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50742460380916908238592993929049750773479763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G001082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G001082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33873250991628716631633715794504348941159921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G001082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G001082P08LogDown_exact : rdn (q11EdgeS003G001082P08LogArgument / pow2z q11EdgeS003G001082P08LogK) = q11EdgeS003G001082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P08LogArgument = N3.frac (33873250991628716631633715794504348941159921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33873250991628716631633715794504348941159921 : Int) * 1 * (25438646296984620828154076727231648025000000 : Int) = (33873250991628716631633715794504348941159921 : Int) * 25438646296984620828154076727231648025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P08LogArgument / pow2z q11EdgeS003G001082P08LogK) = N3.frac (33873250991628716631633715794504348941159921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25438646296984620828154076727231648025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464072926721 : Int) * 25438646296984620828154076727231648025000000 ≤ (33873250991628716631633715794504348941159921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24093600071436717453205695307957408216565696 rfl
  have hInt18 : (33873250991628716631633715794504348941159921 : Int) * 1099511627776 < ((1464072926721 : Int)+1) * 25438646296984620828154076727231648025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1345046225547903374948381419274239808434303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082P08LogArgument / pow2z q11EdgeS003G001082P08LogK)) = N3.frac (1464072926721) 1099511627776 := root129_rdn_cert (1464072926721 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P08LogDown = N3.frac (1464072926721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464072926721 : Int) * 1099511627776 = (1464072926721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082P08LogArgument / pow2z q11EdgeS003G001082P08LogK)) = q11EdgeS003G001082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P08LogUp_exact : rup (q11EdgeS003G001082P08LogArgument / pow2z q11EdgeS003G001082P08LogK) = q11EdgeS003G001082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P08LogArgument = N3.frac (33873250991628716631633715794504348941159921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33873250991628716631633715794504348941159921 : Int) * 1 * (25438646296984620828154076727231648025000000 : Int) = (33873250991628716631633715794504348941159921 : Int) * 25438646296984620828154076727231648025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P08LogArgument / pow2z q11EdgeS003G001082P08LogK) = N3.frac (33873250991628716631633715794504348941159921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25438646296984620828154076727231648025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464072926722 : Int)-1) * 25438646296984620828154076727231648025000000 < (33873250991628716631633715794504348941159921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24093600071436717453205695307957408216565695 rfl
  have hInt18 : (33873250991628716631633715794504348941159921 : Int) * 1099511627776 ≤ (1464072926722 : Int) * 25438646296984620828154076727231648025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1345046225547903374948381419274239808434304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082P08LogArgument / pow2z q11EdgeS003G001082P08LogK)) = N3.frac (1464072926722) 1099511627776 := root129_rup_cert (1464072926722 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P08LogUp = N3.frac (732036463361) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464072926722 : Int) * 549755813888 = (732036463361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082P08LogArgument / pow2z q11EdgeS003G001082P08LogK)) = q11EdgeS003G001082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P08LogY_exact : logCoordinate q11EdgeS003G001082P08LogDown = q11EdgeS003G001082P08LogY := by
  have hBridge1 : q11EdgeS003G001082P08LogDown = N3.frac (1464072926721) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1464072926721 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (364561298945 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082P08LogDown - (1 : Rat)) = N3.frac (364561298945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1464072926721 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2563584554497 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082P08LogDown + (1 : Rat)) = N3.frac (2563584554497) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364561298945 : Int) * 1099511627776 * (2563584554497 : Int) = (364561298945 : Int) * 1099511627776 * (2563584554497 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082P08LogDown - (1 : Rat)) / (q11EdgeS003G001082P08LogDown + (1 : Rat))) = N3.frac (364561298945) (2563584554497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082P08LogDown = ((q11EdgeS003G001082P08LogDown - (1 : Rat)) / (q11EdgeS003G001082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082P08LogDown = N3.frac (364561298945) (2563584554497) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt23 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364561298945 : Int) * 2563584554497 = (364561298945 : Int) * 2563584554497 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082P08LogDown = q11EdgeS003G001082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082P08LogH0 : Rat := ((8553882030099520767425159600613172364783305545282849955369827504985109004479540750248710021551485808645273652562413195418532732 : Rat) / 8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957)
def q11EdgeS003G001082P08LogH1 : Rat := ((436221920047749362818621862922918545216536943561237000671621473729137172709183793401687070409074686151 : Rat) / 1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773)
def q11EdgeS003G001082P08LogH2 : Rat := ((199593543851649624233175096856681408954192843858544972507092994196421776607072 : Rat) / 983533409107580920163241037802029436557439523626753481624837543399103948910985)
def q11EdgeS003G001082P08LogH3 : Rat := ((4344250883645261767459150290539175777642069124884719 : Rat) / 29931178701150615970134629792171939731795228298558133)
def q11EdgeS003G001082P08LogH4 : Rat := ((73487767914807592515170324 : Rat) / 650624611037502614329377891)
def q11EdgeS003G001082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P08LogP1 : Rat := ((132904940688465658113025 : Rat) / 6571965768055581962923009)
def q11EdgeS003G001082P08LogP2 : Rat := ((17663723259404574441129164088000626003674650625 : Rat) / 43190734056494395339299610089714198747179261614081)
def q11EdgeS003G001082P08LogP3 : Rat := ((2347596092128636260336122437582052162024763877914637014526063636890625 : Rat) / 283848025716473570032681396191061886452363498882179936976865091890073289729)
def q11EdgeS003G001082P08LogP4 : Rat := ((312007119384830163012703964327303336153753230934825278653346793435274110676085557215812890625 : Rat) / 1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561)
def q11EdgeS003G001082P08LogP5 : Rat := ((41467287696219876508619897681941316587630688190981464443854735890225880727359102761632103651788027353339908212890625 : Rat) / 12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049)
def q11EdgeS003G001082P08LogP6 : Rat := ((5511207411777644428125698569275541836477228533571993786736489159134052084364076178572132492201094652299914944222235939246091348418212890625 : Rat) / 80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441)
theorem q11EdgeS003G001082P08LogH6_exact : hsum (q11EdgeS003G001082P08LogY ^ 2) 6 0 = q11EdgeS003G001082P08LogH6 := by
  have hBridge1 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt2 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge6 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge8 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082P08LogH5_exact : hsum (q11EdgeS003G001082P08LogY ^ 2) 5 1 = q11EdgeS003G001082P08LogH5 := by
  have hBridge1 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt2 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge6 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge8 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132904940688465658113025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6571965768055581962923009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH6)) = q11EdgeS003G001082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 5 0 q11EdgeS003G001082P08LogH6 q11EdgeS003G001082P08LogH5 q11EdgeS003G001082P08LogH6_exact hBridge32
theorem q11EdgeS003G001082P08LogH4_exact : hsum (q11EdgeS003G001082P08LogY ^ 2) 4 2 = q11EdgeS003G001082P08LogH4 := by
  have hBridge1 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt2 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge6 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge8 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P08LogH4 = N3.frac (73487767914807592515170324) (650624611037502614329377891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72291623448611401592153099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132904940688465658113025 : Int) * (1 : Int) * (72291623448611401592153099 : Int) = (132904940688465658113025 : Int) * 6571965768055581962923009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH5) = N3.frac (132904940688465658113025) (72291623448611401592153099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72291623448611401592153099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650624611037502614329377891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72291623448611401592153099 + (132904940688465658113025 : Int) * 9) * (650624611037502614329377891 : Int) = (73487767914807592515170324 : Int) * 9 * 72291623448611401592153099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH5)) = N3.frac (73487767914807592515170324) (650624611037502614329377891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650624611037502614329377891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650624611037502614329377891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73487767914807592515170324 : Int) * 650624611037502614329377891 = (73487767914807592515170324 : Int) * 650624611037502614329377891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH5)) = q11EdgeS003G001082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 4 1 q11EdgeS003G001082P08LogH5 q11EdgeS003G001082P08LogH4 q11EdgeS003G001082P08LogH5_exact hBridge32
theorem q11EdgeS003G001082P08LogH3_exact : hsum (q11EdgeS003G001082P08LogY ^ 2) 3 3 = q11EdgeS003G001082P08LogH3 := by
  have hBridge1 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt2 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge6 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge8 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P08LogH3 = N3.frac (4344250883645261767459150290539175777642069124884719) (29931178701150615970134629792171939731795228298558133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P08LogH4 = N3.frac (73487767914807592515170324) (650624611037502614329377891) := rfl
  have hInt19 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650624611037502614329377891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4275882671592945138590661398881705675970746899794019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132904940688465658113025 : Int) * (73487767914807592515170324 : Int) * (4275882671592945138590661398881705675970746899794019 : Int) = (9766887436045232695498413093924300238760317870100 : Int) * 6571965768055581962923009 * 650624611037502614329377891 := rfl
  have hBridge23 : ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH4) = N3.frac (9766887436045232695498413093924300238760317870100) (4275882671592945138590661398881705675970746899794019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4275882671592945138590661398881705675970746899794019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29931178701150615970134629792171939731795228298558133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4275882671592945138590661398881705675970746899794019 + (9766887436045232695498413093924300238760317870100 : Int) * 7) * (29931178701150615970134629792171939731795228298558133 : Int) = (4344250883645261767459150290539175777642069124884719 : Int) * 7 * 4275882671592945138590661398881705675970746899794019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH4)) = N3.frac (4344250883645261767459150290539175777642069124884719) (29931178701150615970134629792171939731795228298558133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29931178701150615970134629792171939731795228298558133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29931178701150615970134629792171939731795228298558133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4344250883645261767459150290539175777642069124884719 : Int) * 29931178701150615970134629792171939731795228298558133 = (4344250883645261767459150290539175777642069124884719 : Int) * 29931178701150615970134629792171939731795228298558133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH4)) = q11EdgeS003G001082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 3 2 q11EdgeS003G001082P08LogH4 q11EdgeS003G001082P08LogH3 q11EdgeS003G001082P08LogH4_exact hBridge32
theorem q11EdgeS003G001082P08LogH2_exact : hsum (q11EdgeS003G001082P08LogY ^ 2) 2 4 = q11EdgeS003G001082P08LogH2 := by
  have hBridge1 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt2 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge6 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge8 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P08LogH2 = N3.frac (199593543851649624233175096856681408954192843858544972507092994196421776607072) (983533409107580920163241037802029436557439523626753481624837543399103948910985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P08LogH3 = N3.frac (4344250883645261767459150290539175777642069124884719) (29931178701150615970134629792171939731795228298558133) := rfl
  have hInt19 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29931178701150615970134629792171939731795228298558133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196706681821516184032648207560405887311487904725350696324967508679820789782197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132904940688465658113025 : Int) * (4344250883645261767459150290539175777642069124884719 : Int) * (196706681821516184032648207560405887311487904725350696324967508679820789782197 : Int) = (577372406026688040105377859255104328540987826638855236425097103320197364975 : Int) * 6571965768055581962923009 * 29931178701150615970134629792171939731795228298558133 := rfl
  have hBridge23 : ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH3) = N3.frac (577372406026688040105377859255104328540987826638855236425097103320197364975) (196706681821516184032648207560405887311487904725350696324967508679820789782197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196706681821516184032648207560405887311487904725350696324967508679820789782197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (983533409107580920163241037802029436557439523626753481624837543399103948910985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 196706681821516184032648207560405887311487904725350696324967508679820789782197 + (577372406026688040105377859255104328540987826638855236425097103320197364975 : Int) * 5) * (983533409107580920163241037802029436557439523626753481624837543399103948910985 : Int) = (199593543851649624233175096856681408954192843858544972507092994196421776607072 : Int) * 5 * 196706681821516184032648207560405887311487904725350696324967508679820789782197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH3)) = N3.frac (199593543851649624233175096856681408954192843858544972507092994196421776607072) (983533409107580920163241037802029436557439523626753481624837543399103948910985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (983533409107580920163241037802029436557439523626753481624837543399103948910985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (983533409107580920163241037802029436557439523626753481624837543399103948910985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199593543851649624233175096856681408954192843858544972507092994196421776607072 : Int) * 983533409107580920163241037802029436557439523626753481624837543399103948910985 = (199593543851649624233175096856681408954192843858544972507092994196421776607072 : Int) * 983533409107580920163241037802029436557439523626753481624837543399103948910985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH3)) = q11EdgeS003G001082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 2 3 q11EdgeS003G001082P08LogH3 q11EdgeS003G001082P08LogH2 q11EdgeS003G001082P08LogH3_exact hBridge32
theorem q11EdgeS003G001082P08LogH1_exact : hsum (q11EdgeS003G001082P08LogY ^ 2) 1 5 = q11EdgeS003G001082P08LogH1 := by
  have hBridge1 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt2 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge6 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge8 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P08LogH1 = N3.frac (436221920047749362818621862922918545216536943561237000671621473729137172709183793401687070409074686151) (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P08LogH2 = N3.frac (199593543851649624233175096856681408954192843858544972507092994196421776607072) (983533409107580920163241037802029436557439523626753481624837543399103948910985) := rfl
  have hInt19 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (983533409107580920163241037802029436557439523626753481624837543399103948910985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132904940688465658113025 : Int) * (199593543851649624233175096856681408954192843858544972507092994196421776607072 : Int) * (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 : Int) = (5305393621480832546533911096841953704355195179138234482273782712979103573780038616409480646878062560 : Int) * 6571965768055581962923009 * 983533409107580920163241037802029436557439523626753481624837543399103948910985 := rfl
  have hBridge23 : ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH2) = N3.frac (5305393621480832546533911096841953704355195179138234482273782712979103573780038616409480646878062560) (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 + (5305393621480832546533911096841953704355195179138234482273782712979103573780038616409480646878062560 : Int) * 3) * (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 : Int) = (436221920047749362818621862922918545216536943561237000671621473729137172709183793401687070409074686151 : Int) * 3 * 1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH2)) = N3.frac (436221920047749362818621862922918545216536943561237000671621473729137172709183793401687070409074686151) (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (436221920047749362818621862922918545216536943561237000671621473729137172709183793401687070409074686151 : Int) * 1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 = (436221920047749362818621862922918545216536943561237000671621473729137172709183793401687070409074686151 : Int) * 1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH2)) = q11EdgeS003G001082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 1 4 q11EdgeS003G001082P08LogH2 q11EdgeS003G001082P08LogH1 q11EdgeS003G001082P08LogH2_exact hBridge32
theorem q11EdgeS003G001082P08LogH0_exact : hsum (q11EdgeS003G001082P08LogY ^ 2) 0 6 = q11EdgeS003G001082P08LogH0 := by
  have hBridge1 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt2 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge6 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge8 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P08LogH0 = N3.frac (8553882030099520767425159600613172364783305545282849955369827504985109004479540750248710021551485808645273652562413195418532732) (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P08LogH1 = N3.frac (436221920047749362818621862922918545216536943561237000671621473729137172709183793401687070409074686151) (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773) := rfl
  have hInt19 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132904940688465658113025 : Int) * (436221920047749362818621862922918545216536943561237000671621473729137172709183793401687070409074686151 : Int) * (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 : Int) = (57976048410954737469448308579858821119878785061558317803336794676025684029453863960747207904177892106919100045077368760216775 : Int) * 6571965768055581962923009 * 1292749579278805590816263855478229774536545245146296298568043073048474207406211264355832769286589870773 := rfl
  have hBridge23 : ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH1) = N3.frac (57976048410954737469448308579858821119878785061558317803336794676025684029453863960747207904177892106919100045077368760216775) (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 + (57976048410954737469448308579858821119878785061558317803336794676025684029453863960747207904177892106919100045077368760216775 : Int) * 1) * (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 : Int) = (8553882030099520767425159600613172364783305545282849955369827504985109004479540750248710021551485808645273652562413195418532732 : Int) * 1 * 8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH1)) = N3.frac (8553882030099520767425159600613172364783305545282849955369827504985109004479540750248710021551485808645273652562413195418532732) (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8553882030099520767425159600613172364783305545282849955369827504985109004479540750248710021551485808645273652562413195418532732 : Int) * 8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 = (8553882030099520767425159600613172364783305545282849955369827504985109004479540750248710021551485808645273652562413195418532732 : Int) * 8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P08LogY ^ 2) * q11EdgeS003G001082P08LogH1)) = q11EdgeS003G001082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 0 5 q11EdgeS003G001082P08LogH1 q11EdgeS003G001082P08LogH0 q11EdgeS003G001082P08LogH1_exact hBridge32
theorem q11EdgeS003G001082P08LogP0_exact : (q11EdgeS003G001082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P08LogP0 := by
  have hBridge1 : q11EdgeS003G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082P08LogP1_exact : (q11EdgeS003G001082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P08LogP1 := by
  have hBridge1 : q11EdgeS003G001082P08LogP1 = N3.frac (132904940688465658113025) (6571965768055581962923009) := rfl
  have hBridge2 : q11EdgeS003G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt4 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge8 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge10 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132904940688465658113025 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 1 * 6571965768055581962923009 := rfl
  have hBridge15 : (q11EdgeS003G001082P08LogP0 * (q11EdgeS003G001082P08LogY ^ 2)) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132904940688465658113025 : Int) * 6571965768055581962923009 = (132904940688465658113025 : Int) * 6571965768055581962923009 := rfl
  have hBridge19 : (q11EdgeS003G001082P08LogP0 * (q11EdgeS003G001082P08LogY ^ 2)) = q11EdgeS003G001082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 0 q11EdgeS003G001082P08LogP0 q11EdgeS003G001082P08LogP1 q11EdgeS003G001082P08LogP0_exact hBridge19
theorem q11EdgeS003G001082P08LogP2_exact : (q11EdgeS003G001082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P08LogP2 := by
  have hBridge1 : q11EdgeS003G001082P08LogP2 = N3.frac (17663723259404574441129164088000626003674650625) (43190734056494395339299610089714198747179261614081) := rfl
  have hBridge2 : q11EdgeS003G001082P08LogP1 = N3.frac (132904940688465658113025) (6571965768055581962923009) := rfl
  have hBridge3 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt4 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge8 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge10 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge9.trans hBridge8
  have hInt11 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43190734056494395339299610089714198747179261614081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132904940688465658113025 : Int) * (132904940688465658113025 : Int) * (43190734056494395339299610089714198747179261614081 : Int) = (17663723259404574441129164088000626003674650625 : Int) * 6571965768055581962923009 * 6571965768055581962923009 := rfl
  have hBridge15 : (q11EdgeS003G001082P08LogP1 * (q11EdgeS003G001082P08LogY ^ 2)) = N3.frac (17663723259404574441129164088000626003674650625) (43190734056494395339299610089714198747179261614081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43190734056494395339299610089714198747179261614081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43190734056494395339299610089714198747179261614081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17663723259404574441129164088000626003674650625 : Int) * 43190734056494395339299610089714198747179261614081 = (17663723259404574441129164088000626003674650625 : Int) * 43190734056494395339299610089714198747179261614081 := rfl
  have hBridge19 : (q11EdgeS003G001082P08LogP1 * (q11EdgeS003G001082P08LogY ^ 2)) = q11EdgeS003G001082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 1 q11EdgeS003G001082P08LogP1 q11EdgeS003G001082P08LogP2 q11EdgeS003G001082P08LogP1_exact hBridge19
theorem q11EdgeS003G001082P08LogP3_exact : (q11EdgeS003G001082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P08LogP3 := by
  have hBridge1 : q11EdgeS003G001082P08LogP3 = N3.frac (2347596092128636260336122437582052162024763877914637014526063636890625) (283848025716473570032681396191061886452363498882179936976865091890073289729) := rfl
  have hBridge2 : q11EdgeS003G001082P08LogP2 = N3.frac (17663723259404574441129164088000626003674650625) (43190734056494395339299610089714198747179261614081) := rfl
  have hBridge3 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt4 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge8 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge10 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge9.trans hBridge8
  have hInt11 : (43190734056494395339299610089714198747179261614081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (283848025716473570032681396191061886452363498882179936976865091890073289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17663723259404574441129164088000626003674650625 : Int) * (132904940688465658113025 : Int) * (283848025716473570032681396191061886452363498882179936976865091890073289729 : Int) = (2347596092128636260336122437582052162024763877914637014526063636890625 : Int) * 43190734056494395339299610089714198747179261614081 * 6571965768055581962923009 := rfl
  have hBridge15 : (q11EdgeS003G001082P08LogP2 * (q11EdgeS003G001082P08LogY ^ 2)) = N3.frac (2347596092128636260336122437582052162024763877914637014526063636890625) (283848025716473570032681396191061886452363498882179936976865091890073289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (283848025716473570032681396191061886452363498882179936976865091890073289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283848025716473570032681396191061886452363498882179936976865091890073289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2347596092128636260336122437582052162024763877914637014526063636890625 : Int) * 283848025716473570032681396191061886452363498882179936976865091890073289729 = (2347596092128636260336122437582052162024763877914637014526063636890625 : Int) * 283848025716473570032681396191061886452363498882179936976865091890073289729 := rfl
  have hBridge19 : (q11EdgeS003G001082P08LogP2 * (q11EdgeS003G001082P08LogY ^ 2)) = q11EdgeS003G001082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 2 q11EdgeS003G001082P08LogP2 q11EdgeS003G001082P08LogP3 q11EdgeS003G001082P08LogP2_exact hBridge19
theorem q11EdgeS003G001082P08LogP4_exact : (q11EdgeS003G001082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P08LogP4 := by
  have hBridge1 : q11EdgeS003G001082P08LogP4 = N3.frac (312007119384830163012703964327303336153753230934825278653346793435274110676085557215812890625) (1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561) := rfl
  have hBridge2 : q11EdgeS003G001082P08LogP3 = N3.frac (2347596092128636260336122437582052162024763877914637014526063636890625) (283848025716473570032681396191061886452363498882179936976865091890073289729) := rfl
  have hBridge3 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt4 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge8 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge10 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge9.trans hBridge8
  have hInt11 : (283848025716473570032681396191061886452363498882179936976865091890073289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2347596092128636260336122437582052162024763877914637014526063636890625 : Int) * (132904940688465658113025 : Int) * (1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561 : Int) = (312007119384830163012703964327303336153753230934825278653346793435274110676085557215812890625 : Int) * 283848025716473570032681396191061886452363498882179936976865091890073289729 * 6571965768055581962923009 := rfl
  have hBridge15 : (q11EdgeS003G001082P08LogP3 * (q11EdgeS003G001082P08LogY ^ 2)) = N3.frac (312007119384830163012703964327303336153753230934825278653346793435274110676085557215812890625) (1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312007119384830163012703964327303336153753230934825278653346793435274110676085557215812890625 : Int) * 1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561 = (312007119384830163012703964327303336153753230934825278653346793435274110676085557215812890625 : Int) * 1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561 := rfl
  have hBridge19 : (q11EdgeS003G001082P08LogP3 * (q11EdgeS003G001082P08LogY ^ 2)) = q11EdgeS003G001082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 3 q11EdgeS003G001082P08LogP3 q11EdgeS003G001082P08LogP4 q11EdgeS003G001082P08LogP3_exact hBridge19
theorem q11EdgeS003G001082P08LogP5_exact : (q11EdgeS003G001082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P08LogP5 := by
  have hBridge1 : q11EdgeS003G001082P08LogP5 = N3.frac (41467287696219876508619897681941316587630688190981464443854735890225880727359102761632103651788027353339908212890625) (12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049) := rfl
  have hBridge2 : q11EdgeS003G001082P08LogP4 = N3.frac (312007119384830163012703964327303336153753230934825278653346793435274110676085557215812890625) (1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561) := rfl
  have hBridge3 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt4 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge8 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge10 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge9.trans hBridge8
  have hInt11 : (1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312007119384830163012703964327303336153753230934825278653346793435274110676085557215812890625 : Int) * (132904940688465658113025 : Int) * (12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049 : Int) = (41467287696219876508619897681941316587630688190981464443854735890225880727359102761632103651788027353339908212890625 : Int) * 1865439508338824806372675116130201694857929646675752234585920740329688610975773830239296925377474561 * 6571965768055581962923009 := rfl
  have hBridge15 : (q11EdgeS003G001082P08LogP4 * (q11EdgeS003G001082P08LogY ^ 2)) = N3.frac (41467287696219876508619897681941316587630688190981464443854735890225880727359102761632103651788027353339908212890625) (12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41467287696219876508619897681941316587630688190981464443854735890225880727359102761632103651788027353339908212890625 : Int) * 12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049 = (41467287696219876508619897681941316587630688190981464443854735890225880727359102761632103651788027353339908212890625 : Int) * 12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049 := rfl
  have hBridge19 : (q11EdgeS003G001082P08LogP4 * (q11EdgeS003G001082P08LogY ^ 2)) = q11EdgeS003G001082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 4 q11EdgeS003G001082P08LogP4 q11EdgeS003G001082P08LogP5 q11EdgeS003G001082P08LogP4_exact hBridge19
theorem q11EdgeS003G001082P08LogP6_exact : (q11EdgeS003G001082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P08LogP6 := by
  have hBridge1 : q11EdgeS003G001082P08LogP6 = N3.frac (5511207411777644428125698569275541836477228533571993786736489159134052084364076178572132492201094652299914944222235939246091348418212890625) (80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441) := rfl
  have hBridge2 : q11EdgeS003G001082P08LogP5 = N3.frac (41467287696219876508619897681941316587630688190981464443854735890225880727359102761632103651788027353339908212890625) (12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049) := rfl
  have hBridge3 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hInt4 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge8 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge10 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge9.trans hBridge8
  have hInt11 : (12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41467287696219876508619897681941316587630688190981464443854735890225880727359102761632103651788027353339908212890625 : Int) * (132904940688465658113025 : Int) * (80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441 : Int) = (5511207411777644428125698569275541836477228533571993786736489159134052084364076178572132492201094652299914944222235939246091348418212890625 : Int) * 12259604591181191962418053812457883901390226205225529058537504632480639712049187426100956441049506373071218690501206099074049 * 6571965768055581962923009 := rfl
  have hBridge15 : (q11EdgeS003G001082P08LogP5 * (q11EdgeS003G001082P08LogY ^ 2)) = N3.frac (5511207411777644428125698569275541836477228533571993786736489159134052084364076178572132492201094652299914944222235939246091348418212890625) (80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5511207411777644428125698569275541836477228533571993786736489159134052084364076178572132492201094652299914944222235939246091348418212890625 : Int) * 80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441 = (5511207411777644428125698569275541836477228533571993786736489159134052084364076178572132492201094652299914944222235939246091348418212890625 : Int) * 80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441 := rfl
  have hBridge19 : (q11EdgeS003G001082P08LogP5 * (q11EdgeS003G001082P08LogY ^ 2)) = q11EdgeS003G001082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08LogY ^ 2) 5 q11EdgeS003G001082P08LogP5 q11EdgeS003G001082P08LogP6 q11EdgeS003G001082P08LogP5_exact hBridge19
def q11EdgeS003G001082P08LogPositive : QI := ⟨((19678242805 : Rat) / 68719476736), ((314851884925 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P08LogPositive_exact : logPos q11EdgeS003G001082P08LogArgument q11EdgeS003G001082P08LogK = q11EdgeS003G001082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082P08LogArgument q11EdgeS003G001082P08LogK q11EdgeS003G001082P08LogDown q11EdgeS003G001082P08LogUp q11EdgeS003G001082P08LogY q11EdgeS003G001082P08LogH0 q11EdgeS003G001082P08LogP6 q11EdgeS003G001082P08LogPositive
    q11EdgeS003G001082P08LogDown_exact q11EdgeS003G001082P08LogUp_exact q11EdgeS003G001082P08LogY_exact q11EdgeS003G001082P08LogH0_exact q11EdgeS003G001082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P08LogDown = N3.frac (1464072926721) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082P08LogUp = N3.frac (732036463361) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G001082P08LogY = N3.frac (364561298945) (2563584554497) := rfl
  have hBridge7 : q11EdgeS003G001082P08LogH0 = N3.frac (8553882030099520767425159600613172364783305545282849955369827504985109004479540750248710021551485808645273652562413195418532732) (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957) := rfl
  have hBridge8 : q11EdgeS003G001082P08LogP6 = N3.frac (5511207411777644428125698569275541836477228533571993786736489159134052084364076178572132492201094652299914944222235939246091348418212890625) (80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1464072926721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464072926720 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2563584554497 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2563584554496 rfl
  have hInt15 : (0 : Int) * 2563584554497 ≤ (364561298945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364561298945 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G001082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364561298945 : Int) * (8553882030099520767425159600613172364783305545282849955369827504985109004479540750248710021551485808645273652562413195418532732 : Int) * (21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 : Int) = (3118414343915374878594519427073475535782579243039137297161159593077959801555477199587729557267448610594454673513137982205588415703919567740 : Int) * 2563584554497 * 8495905981688566029955711292033313543663426760221291637566490710309083320450086886287962813647307916538354552517335826658315957 := rfl
  have hBridge21 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0) = N3.frac (3118414343915374878594519427073475535782579243039137297161159593077959801555477199587729557267448610594454673513137982205588415703919567740) (21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3118414343915374878594519427073475535782579243039137297161159593077959801555477199587729557267448610594454673513137982205588415703919567740 : Int) * (21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 : Int) = (6236828687830749757189038854146951071565158486078274594322319186155919603110954399175459114534897221188909347026275964411176831407839135480 : Int) * 1 * 21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) = N3.frac (6236828687830749757189038854146951071565158486078274594322319186155919603110954399175459114534897221188909347026275964411176831407839135480) (21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (206547242846599931821347222017106888332507136784482685403291922797289285065150028823197092348088471676445166053727484162744638561426266597393323252621026826354177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364561298945 : Int) * (5511207411777644428125698569275541836477228533571993786736489159134052084364076178572132492201094652299914944222235939246091348418212890625 : Int) * (206547242846599931821347222017106888332507136784482685403291922797289285065150028823197092348088471676445166053727484162744638561426266597393323252621026826354177 : Int) = (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625 : Int) * 2563584554497 * 80569701703139841150285976081526491448812368891509141954446289445824722819177643392083647100263695483169972867059179374278686815808361767004376893441 := rfl
  have hBridge31 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) = N3.frac (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625) (206547242846599931821347222017106888332507136784482685403291922797289285065150028823197092348088471676445166053727484162744638561426266597393323252621026826354177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2563584554497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (364561298945 : Int) * (364561298945 : Int) * (6571965768055581962923009 : Int) = (132904940688465658113025 : Int) * 2563584554497 * 2563584554497 := rfl
  have hBridge36 : (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) = N3.frac (132904940688465658113025) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G001082P08LogY ^ 2) = (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogY) := pow_two q11EdgeS003G001082P08LogY
  have hBridge38 : (q11EdgeS003G001082P08LogY ^ 2) = N3.frac (132904940688465658113025) (6571965768055581962923009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6571965768055581962923009 - (132904940688465658113025 : Int) * 1) * (6571965768055581962923009 : Int) = (6439060827367116304809984 : Int) * 1 * 6571965768055581962923009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2)) = N3.frac (6439060827367116304809984) (6571965768055581962923009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (206547242846599931821347222017106888332507136784482685403291922797289285065150028823197092348088471676445166053727484162744638561426266597393323252621026826354177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6571965768055581962923009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202370235535739375562428182629019499023136630061426785861863349038385267914091938919727696782259514792948092221521975409188254323604693832236162694359797414756352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6439060827367116304809984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625 : Int) * 6571965768055581962923009 * (202370235535739375562428182629019499023136630061426785861863349038385267914091938919727696782259514792948092221521975409188254323604693832236162694359797414756352 : Int) = (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625 : Int) * 206547242846599931821347222017106888332507136784482685403291922797289285065150028823197092348088471676445166053727484162744638561426266597393323252621026826354177 * (6439060827367116304809984 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))) = N3.frac (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625) (202370235535739375562428182629019499023136630061426785861863349038385267914091938919727696782259514792948092221521975409188254323604693832236162694359797414756352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (202370235535739375562428182629019499023136630061426785861863349038385267914091938919727696782259514792948092221521975409188254323604693832236162694359797414756352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101185117767869687781214091314509749511568315030713392930931674519192633957045969459863848391129757396474046110760987704594127161802346916118081347179898707378176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625 : Int) * (101185117767869687781214091314509749511568315030713392930931674519192633957045969459863848391129757396474046110760987704594127161802346916118081347179898707378176 : Int) = (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625 : Int) * 1 * 202370235535739375562428182629019499023136630061426785861863349038385267914091938919727696782259514792948092221521975409188254323604693832236162694359797414756352 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2)))) = N3.frac (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625) (101185117767869687781214091314509749511568315030713392930931674519192633957045969459863848391129757396474046110760987704594127161802346916118081347179898707378176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G001082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G001082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G001082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((732036463361 : Int) * 1099511627776 - (1464072926721 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G001082P08LogUp - q11EdgeS003G001082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464072926721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1464072926721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1464072926721 : Int) = (1 : Int) * 1099511627776 * (1464072926721 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G001082P08LogUp - q11EdgeS003G001082P08LogDown) / q11EdgeS003G001082P08LogDown) = N3.frac (1) (1464072926721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101185117767869687781214091314509749511568315030713392930931674519192633957045969459863848391129757396474046110760987704594127161802346916118081347179898707378176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6236828687830749757189038854146951071565158486078274594322319186155919603110954399175459114534897221188909347026275964411176831407839135480 : Int) * 101185117767869687781214091314509749511568315030713392930931674519192633957045969459863848391129757396474046110760987704594127161802346916118081347179898707378176 - (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625 : Int) * 21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629) * (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) = (6693219881337620030718995334584678578872326169718505666077665122477464902783093779866383701875321731541032792271806051108871317648991255219060622131255774527704345 : Int) * 21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 * 101185117767869687781214091314509749511568315030713392930931674519192633957045969459863848391129757396474046110760987704594127161802346916118081347179898707378176 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))))) = N3.frac (6693219881337620030718995334584678578872326169718505666077665122477464902783093779866383701875321731541032792271806051108871317648991255219060622131255774527704345) (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G001082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6693219881337620030718995334584678578872326169718505666077665122477464902783093779866383701875321731541032792271806051108871317648991255219060622131255774527704345 : Int) * 1 + (0 : Int) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656) * (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) = (6693219881337620030718995334584678578872326169718505666077665122477464902783093779866383701875321731541032792271806051108871317648991255219060622131255774527704345 : Int) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))))) + ((q11EdgeS003G001082P08LogK : Rat) * L2.lo)) = N3.frac (6693219881337620030718995334584678578872326169718505666077665122477464902783093779866383701875321731541032792271806051108871317648991255219060622131255774527704345) (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101185117767869687781214091314509749511568315030713392930931674519192633957045969459863848391129757396474046110760987704594127161802346916118081347179898707378176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6236828687830749757189038854146951071565158486078274594322319186155919603110954399175459114534897221188909347026275964411176831407839135480 : Int) * 101185117767869687781214091314509749511568315030713392930931674519192633957045969459863848391129757396474046110760987704594127161802346916118081347179898707378176 + (2009172932792969544229846362150619599524829217112623595566123800282820839257052335955188396735471148593350123778675556763817165993470262501793212890625 : Int) * 21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629) * (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) = (6693219882265857925669347264018867598185912424698976764383697223629014098513757007603141881086618770832820462921933808294619424873874785908043883407084238883173095 : Int) * 21779973351115479985702780089227974366115122248414287963824803676803400449228489479909469047677736496902358913928586155053196128866111208629 * 101185117767869687781214091314509749511568315030713392930931674519192633957045969459863848391129757396474046110760987704594127161802346916118081347179898707378176 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))))) = N3.frac (6693219882265857925669347264018867598185912424698976764383697223629014098513757007603141881086618770832820462921933808294619424873874785908043883407084238883173095) (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464072926721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6693219882265857925669347264018867598185912424698976764383697223629014098513757007603141881086618770832820462921933808294619424873874785908043883407084238883173095 : Int) * 1464072926721 + (1 : Int) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656) * (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) = (6693219882281822814970815852675155340148069499777938390944206041491628108176134165363317338494224738807305820660856686048744627035448650443724523271192712568025831 : Int) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 * 1464072926721 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))))) + ((q11EdgeS003G001082P08LogUp - q11EdgeS003G001082P08LogDown) / q11EdgeS003G001082P08LogDown)) = N3.frac (6693219882281822814970815852675155340148069499777938390944206041491628108176134165363317338494224738807305820660856686048744627035448650443724523271192712568025831) (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G001082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6693219882281822814970815852675155340148069499777938390944206041491628108176134165363317338494224738807305820660856686048744627035448650443724523271192712568025831 : Int) * 1 + (0 : Int) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656) * (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Int) = (6693219882281822814970815852675155340148069499777938390944206041491628108176134165363317338494224738807305820660856686048744627035448650443724523271192712568025831 : Int) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))))) + ((q11EdgeS003G001082P08LogUp - q11EdgeS003G001082P08LogDown) / q11EdgeS003G001082P08LogDown)) + ((q11EdgeS003G001082P08LogK : Rat) * L2.hi)) = N3.frac (6693219882281822814970815852675155340148069499777938390944206041491628108176134165363317338494224738807305820660856686048744627035448650443724523271192712568025831) (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (314851884880 : Int) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 ≤ (6693219881337620030718995334584678578872326169718505666077665122477464902783093779866383701875321731541032792271806051108871317648991255219060622131255774527704345 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6927229671050130073698610462408834964169881030270541997389609046563436626542031610329235805946648169174861164867705067557515919841739030336546690426664090274365440 rfl
  have hInt114 : (6693219881337620030718995334584678578872326169718505666077665122477464902783093779866383701875321731541032792271806051108871317648991255219060622131255774527704345 : Int) * 1099511627776 < ((314851884880 : Int)+1) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16446532533327767803761844631242917173002399741824251769655607767370061817535587334899313172404325789410643486718083092203727454534603107286730100771892511129993215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))))) + ((q11EdgeS003G001082P08LogK : Rat) * L2.lo))) = N3.frac (314851884880) 1099511627776 := root129_rdn_cert (314851884880 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((314851884925 : Int)-1) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 < (6693219882281822814970815852675155340148069499777938390944206041491628108176134165363317338494224738807305820660856686048744627035448650443724523271192712568025831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16643632941773139602494345375924852146611233199273174471173644393717161206566843475770407249305207300302779133119468328782637920825860139790772584393306222689779711 rfl
  have hInt118 : (6693219882281822814970815852675155340148069499777938390944206041491628108176134165363317338494224738807305820660856686048744627035448650443724523271192712568025831 : Int) * 1099511627776 ≤ (314851884925 : Int) * 23373762204377897877460455093651752137172280772094793767045216813933498444077618945228548978350973958585504651585788159761243374376342137623276791198556601404358656 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6730129262604758274966109717726899990561047572821619295871572420216337237510775469458141729045766658282725518466319830978605453550481997832504206805250378714578944 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))))) + ((q11EdgeS003G001082P08LogUp - q11EdgeS003G001082P08LogDown) / q11EdgeS003G001082P08LogDown)) + ((q11EdgeS003G001082P08LogK : Rat) * L2.hi))) = N3.frac (314851884925) 1099511627776 := root129_rup_cert (314851884925 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G001082P08LogPositive.lo = N3.frac (19678242805) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G001082P08LogPositive.hi = N3.frac (314851884925) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (314851884880 : Int) * 68719476736 = (19678242805 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))))) + ((q11EdgeS003G001082P08LogK : Rat) * L2.lo))) = q11EdgeS003G001082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (314851884925 : Int) * 1099511627776 = (314851884925 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P08LogY * q11EdgeS003G001082P08LogP6) / ((1 : Rat) - (q11EdgeS003G001082P08LogY ^ 2))))) + ((q11EdgeS003G001082P08LogUp - q11EdgeS003G001082P08LogDown) / q11EdgeS003G001082P08LogDown)) + ((q11EdgeS003G001082P08LogK : Rat) * L2.hi))) = q11EdgeS003G001082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G001082P08LogValue : QI := ⟨((19678242805 : Rat) / 68719476736), ((314851884925 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P08LogValue_exact : logI q11EdgeS003G001082P08LogArgument = q11EdgeS003G001082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082P08LogArgument q11EdgeS003G001082P08LogK q11EdgeS003G001082P08LogPositive q11EdgeS003G001082P08LogValue q11EdgeS003G001082P08LogK_exact q11EdgeS003G001082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P08LogArgument = N3.frac (33873250991628716631633715794504348941159921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (33873250991628716631633715794504348941159921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33873250991628716631633715794504348941159920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P08LogPositive.lo = N3.frac (19678242805) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G001082P08LogPositive.hi = N3.frac (314851884925) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G001082P08LogValue.lo = N3.frac (19678242805) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G001082P08LogValue.hi = N3.frac (314851884925) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19678242805 : Int) * 68719476736 = (19678242805 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G001082P08LogPositive.lo = q11EdgeS003G001082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314851884925 : Int) * 1099511627776 = (314851884925 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G001082P08LogPositive.hi = q11EdgeS003G001082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082P08AtanMagnitude : Rat := ((5720847820843704015911 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082P08AtanReduced : Rat := ((1070117377850000000000 : Rat) / 5720847820843704015911)
def q11EdgeS003G001082P08AtanRatio : Rat := ((-1440378309443704015911 : Rat) / 23953508661224816063644)
def q11EdgeS003G001082P08AtanDown : Rat := ((-66116105245 : Rat) / 1099511627776)
def q11EdgeS003G001082P08AtanUp : Rat := ((-16529026311 : Rat) / 274877906944)
def q11EdgeS003G001082P08AtanIndex : Nat := 1
theorem q11EdgeS003G001082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082P08AtanArgument = q11EdgeS003G001082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082P08AtanArgument = N3.frac (5720847820843704015911) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (5720847820843704015911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5720847820843704015911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082P08AtanMagnitude = N3.frac (5720847820843704015911) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5720847820843704015911 : Int) * 1070117377850000000000 = (5720847820843704015911 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082P08AtanArgument = q11EdgeS003G001082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082P08AtanMagnitude = q11EdgeS003G001082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G001082P08AtanMagnitude = N3.frac (5720847820843704015911) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (5720847820843704015911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4650730442993704015910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (5720847820843704015911 : Int) = (1070117377850000000000 : Int) * 1 * (5720847820843704015911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082P08AtanMagnitude) = N3.frac (1070117377850000000000) (5720847820843704015911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082P08AtanReduced = N3.frac (1070117377850000000000) (5720847820843704015911) := rfl
  have hInt14 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 5720847820843704015911 = (1070117377850000000000 : Int) * 5720847820843704015911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082P08AtanMagnitude) = q11EdgeS003G001082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082P08AtanIndex_exact : atIdx q11EdgeS003G001082P08AtanReduced = q11EdgeS003G001082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G001082P08AtanReduced = N3.frac (1070117377850000000000) (5720847820843704015911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5720847820843704015911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5720847820843704015910 rfl
  have hInt12 : (1 : Int) * 5720847820843704015911 ≤ (1070117377850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2840091201956295984089 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G001082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5720847820843704015911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5720847820843704015910 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1070117377850000000000 : Int) * 8 < (3 : Int) * 5720847820843704015911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8601604439731112047732 rfl
  have hBridge25 : q11EdgeS003G001082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G001082P08AtanIndex]
theorem q11EdgeS003G001082P08AtanRatio_exact : (q11EdgeS003G001082P08AtanReduced - (q11EdgeS003G001082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082P08AtanReduced * ((q11EdgeS003G001082P08AtanIndex : Rat) / 4)) = q11EdgeS003G001082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G001082P08AtanReduced = N3.frac (1070117377850000000000) (5720847820843704015911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G001082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G001082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G001082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22883391283374816063644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 4 - (1 : Int) * 5720847820843704015911) * (22883391283374816063644 : Int) = (-1440378309443704015911 : Int) * 5720847820843704015911 * 4 := rfl
  have hBridge16 : (q11EdgeS003G001082P08AtanReduced - ((q11EdgeS003G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1440378309443704015911) (22883391283374816063644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (1 : Int) * (5720847820843704015911 : Int) = (267529344462500000000 : Int) * 5720847820843704015911 * 4 := rfl
  have hBridge22 : (q11EdgeS003G001082P08AtanReduced * ((q11EdgeS003G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (267529344462500000000) (5720847820843704015911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5720847820843704015911 + (267529344462500000000 : Int) * 1) * (5720847820843704015911 : Int) = (5988377165306204015911 : Int) * 1 * 5720847820843704015911 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082P08AtanReduced * ((q11EdgeS003G001082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5988377165306204015911) (5720847820843704015911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22883391283374816063644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5720847820843704015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23953508661224816063644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5988377165306204015911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1440378309443704015911 : Int) * 5720847820843704015911 * (23953508661224816063644 : Int) = (-1440378309443704015911 : Int) * 22883391283374816063644 * (5988377165306204015911 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P08AtanReduced - ((q11EdgeS003G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P08AtanReduced * ((q11EdgeS003G001082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1440378309443704015911) (23953508661224816063644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082P08AtanRatio = N3.frac (-1440378309443704015911) (23953508661224816063644) := rfl
  have hInt35 : (23953508661224816063644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23953508661224816063644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1440378309443704015911 : Int) * 23953508661224816063644 = (-1440378309443704015911 : Int) * 23953508661224816063644 := rfl
  have hBridge38 : ((q11EdgeS003G001082P08AtanReduced - ((q11EdgeS003G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P08AtanReduced * ((q11EdgeS003G001082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082P08AtanDown_exact : rdn q11EdgeS003G001082P08AtanRatio = q11EdgeS003G001082P08AtanDown := by
  have hBridge1 : q11EdgeS003G001082P08AtanRatio = N3.frac (-1440378309443704015911) (23953508661224816063644) := rfl
  have hInt2 : 0 < (23953508661224816063644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-66116105245 : Int) * 23953508661224816063644 ≤ (-1440378309443704015911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2868953900601508668844 rfl
  have hInt4 : (-1440378309443704015911 : Int) * 1099511627776 < ((-66116105245 : Int)+1) * 23953508661224816063644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21084554760623307394799 rfl
  have hBridge5 : (rdn q11EdgeS003G001082P08AtanRatio) = N3.frac (-66116105245) 1099511627776 := root129_rdn_cert (-66116105245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66116105245 : Int) * 1099511627776 = (-66116105245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082P08AtanRatio) = q11EdgeS003G001082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082P08AtanUp_exact : rup q11EdgeS003G001082P08AtanRatio = q11EdgeS003G001082P08AtanUp := by
  have hBridge1 : q11EdgeS003G001082P08AtanRatio = N3.frac (-1440378309443704015911) (23953508661224816063644) := rfl
  have hInt2 : 0 < (23953508661224816063644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-66116105244 : Int)-1) * 23953508661224816063644 < (-1440378309443704015911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2868953900601508668843 rfl
  have hInt4 : (-1440378309443704015911 : Int) * 1099511627776 ≤ (-66116105244 : Int) * 23953508661224816063644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21084554760623307394800 rfl
  have hBridge5 : (rup q11EdgeS003G001082P08AtanRatio) = N3.frac (-66116105244) 1099511627776 := root129_rup_cert (-66116105244 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P08AtanUp = N3.frac (-16529026311) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66116105244 : Int) * 274877906944 = (-16529026311 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082P08AtanRatio) = q11EdgeS003G001082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082P08AtanH0 : Rat := ((1787346957176658065822047112823696257741841296959511420218740391877927725793857519775408565088747256990207859248917947034793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G001082P08AtanH1 : Rat := ((492345286887852901088068616106031767463727831314659581847475673647568011942016249699755430761138591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G001082P08AtanH2 : Rat := ((1221271467194793038600447823711005626377686985920192603772744364117684904893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G001082P08AtanH3 : Rat := ((144282949810436978554710544874950040371158155385199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G001082P08AtanH4 : Rat := ((13258841961406009673177711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G001082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P08AtanP1 : Rat := ((4371339372767916510025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G001082P08AtanP2 : Rat := ((19108607911911001733951926174968975925500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G001082P08AtanP3 : Rat := ((83530210124121085138735123123817332041069644378466184350956265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G001082P08AtanP4 : Rat := ((365138896331147733802486911760663703179255339042212511903025002325917292770156875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G001082P08AtanP5 : Rat := ((1596146034061368625664381553338372558503789436219538580208355796862633568928273611082391974409227558603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G001082P08AtanP6 : Rat := ((6977296003379820629538891713833768532781579616783611950936936054439508316335269694694885724642567474748388327138550381445556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G001082P08AtanH6_exact : hsum (-q11EdgeS003G001082P08AtanDown ^ 2) 6 0 = q11EdgeS003G001082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge8 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (-4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082P08AtanH5_exact : hsum (-q11EdgeS003G001082P08AtanDown ^ 2) 5 1 = q11EdgeS003G001082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge8 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (-4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4371339372767916510025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH6)) = q11EdgeS003G001082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P08AtanDown ^ 2) 5 0 q11EdgeS003G001082P08AtanH6 q11EdgeS003G001082P08AtanH5 q11EdgeS003G001082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_14ba260449618ae6 : q11EdgeS003G001082P08AtanH4 = N3.frac (13258841961406009673177711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanH4_exact : hsum (-q11EdgeS003G001082P08AtanDown ^ 2) 4 2 = q11EdgeS003G001082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge8 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (-4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P08AtanH4 = N3.frac (13258841961406009673177711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14ba260449618ae6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4371339372767916510025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4371339372767916510025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH5) = N3.frac (-4371339372767916510025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4371339372767916510025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13258841961406009673177711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH5)) = N3.frac (13258841961406009673177711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13258841961406009673177711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13258841961406009673177711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH5)) = q11EdgeS003G001082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P08AtanDown ^ 2) 4 1 q11EdgeS003G001082P08AtanH5 q11EdgeS003G001082P08AtanH4 q11EdgeS003G001082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d7147693135688bf : q11EdgeS003G001082P08AtanH3 = N3.frac (144282949810436978554710544874950040371158155385199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanH3_exact : hsum (-q11EdgeS003G001082P08AtanDown ^ 2) 3 3 = q11EdgeS003G001082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge8 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (-4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P08AtanH3 = N3.frac (144282949810436978554710544874950040371158155385199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d7147693135688bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P08AtanH4 = N3.frac (13258841961406009673177711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14ba260449618ae6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4371339372767916510025 : Int) * (13258841961406009673177711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-57958897903201478207750509137425510682738052775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH4) = N3.frac (-57958897903201478207750509137425510682738052775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-57958897903201478207750509137425510682738052775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144282949810436978554710544874950040371158155385199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH4)) = N3.frac (144282949810436978554710544874950040371158155385199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144282949810436978554710544874950040371158155385199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144282949810436978554710544874950040371158155385199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH4)) = q11EdgeS003G001082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P08AtanDown ^ 2) 3 2 q11EdgeS003G001082P08AtanH4 q11EdgeS003G001082P08AtanH3 q11EdgeS003G001082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_769a46a3b726b537 : q11EdgeS003G001082P08AtanH2 = N3.frac (1221271467194793038600447823711005626377686985920192603772744364117684904893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanH2_exact : hsum (-q11EdgeS003G001082P08AtanDown ^ 2) 2 4 = q11EdgeS003G001082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge8 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (-4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P08AtanH2 = N3.frac (1221271467194793038600447823711005626377686985920192603772744364117684904893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_769a46a3b726b537
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P08AtanH3 = N3.frac (144282949810436978554710544874950040371158155385199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d7147693135688bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4371339372767916510025 : Int) * (144282949810436978554710544874950040371158155385199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-630709739325460360155468860767381018151870922922266841105746675620119975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH3) = N3.frac (-630709739325460360155468860767381018151870922922266841105746675620119975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-630709739325460360155468860767381018151870922922266841105746675620119975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221271467194793038600447823711005626377686985920192603772744364117684904893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH3)) = N3.frac (1221271467194793038600447823711005626377686985920192603772744364117684904893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221271467194793038600447823711005626377686985920192603772744364117684904893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221271467194793038600447823711005626377686985920192603772744364117684904893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH3)) = q11EdgeS003G001082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P08AtanDown ^ 2) 2 3 q11EdgeS003G001082P08AtanH3 q11EdgeS003G001082P08AtanH2 q11EdgeS003G001082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c889a589814cf73 : q11EdgeS003G001082P08AtanH1 = N3.frac (492345286887852901088068616106031767463727831314659581847475673647568011942016249699755430761138591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanH1_exact : hsum (-q11EdgeS003G001082P08AtanDown ^ 2) 1 5 = q11EdgeS003G001082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge8 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (-4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P08AtanH1 = N3.frac (492345286887852901088068616106031767463727831314659581847475673647568011942016249699755430761138591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c889a589814cf73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P08AtanH2 = N3.frac (1221271467194793038600447823711005626377686985920192603772744364117684904893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_769a46a3b726b537
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4371339372767916510025 : Int) * (1221271467194793038600447823711005626377686985920192603772744364117684904893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1067718409877327945181398019134771009496913349727208010290937759364744713311717355548811321210465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH2) = N3.frac (-1067718409877327945181398019134771009496913349727208010290937759364744713311717355548811321210465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1067718409877327945181398019134771009496913349727208010290937759364744713311717355548811321210465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492345286887852901088068616106031767463727831314659581847475673647568011942016249699755430761138591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH2)) = N3.frac (492345286887852901088068616106031767463727831314659581847475673647568011942016249699755430761138591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492345286887852901088068616106031767463727831314659581847475673647568011942016249699755430761138591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492345286887852901088068616106031767463727831314659581847475673647568011942016249699755430761138591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH2)) = q11EdgeS003G001082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P08AtanDown ^ 2) 1 4 q11EdgeS003G001082P08AtanH2 q11EdgeS003G001082P08AtanH1 q11EdgeS003G001082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f1bbd37496d557f6 : q11EdgeS003G001082P08AtanH0 = N3.frac (1787346957176658065822047112823696257741841296959511420218740391877927725793857519775408565088747256990207859248917947034793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanH0_exact : hsum (-q11EdgeS003G001082P08AtanDown ^ 2) 0 6 = q11EdgeS003G001082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge8 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (-4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P08AtanH0 = N3.frac (1787346957176658065822047112823696257741841296959511420218740391877927725793857519775408565088747256990207859248917947034793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1bbd37496d557f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P08AtanH1 = N3.frac (492345286887852901088068616106031767463727831314659581847475673647568011942016249699755430761138591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c889a589814cf73
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4371339372767916510025 : Int) * (492345286887852901088068616106031767463727831314659581847475673647568011942016249699755430761138591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2152208337569586809504873374390971168644817471140474172906542204741076263813428102935664734388260194873038928196065874775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH1) = N3.frac (-2152208337569586809504873374390971168644817471140474172906542204741076263813428102935664734388260194873038928196065874775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2152208337569586809504873374390971168644817471140474172906542204741076263813428102935664734388260194873038928196065874775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787346957176658065822047112823696257741841296959511420218740391877927725793857519775408565088747256990207859248917947034793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH1)) = N3.frac (1787346957176658065822047112823696257741841296959511420218740391877927725793857519775408565088747256990207859248917947034793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787346957176658065822047112823696257741841296959511420218740391877927725793857519775408565088747256990207859248917947034793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787346957176658065822047112823696257741841296959511420218740391877927725793857519775408565088747256990207859248917947034793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P08AtanDown ^ 2)) * q11EdgeS003G001082P08AtanH1)) = q11EdgeS003G001082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P08AtanDown ^ 2) 0 5 q11EdgeS003G001082P08AtanH1 q11EdgeS003G001082P08AtanH0 q11EdgeS003G001082P08AtanH1_exact hBridge33
theorem q11EdgeS003G001082P08AtanP0_exact : (q11EdgeS003G001082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1952e698311c73dd : q11EdgeS003G001082P08AtanP1 = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanP1_exact : (q11EdgeS003G001082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G001082P08AtanP1 = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1952e698311c73dd
  have hBridge2 : q11EdgeS003G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge10 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4371339372767916510025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P08AtanP0 * (q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4371339372767916510025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4371339372767916510025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P08AtanP0 * (q11EdgeS003G001082P08AtanDown ^ 2)) = q11EdgeS003G001082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08AtanDown ^ 2) 0 q11EdgeS003G001082P08AtanP0 q11EdgeS003G001082P08AtanP1 q11EdgeS003G001082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a85367d66b9bbe32 : q11EdgeS003G001082P08AtanP2 = N3.frac (19108607911911001733951926174968975925500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanP2_exact : (q11EdgeS003G001082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G001082P08AtanP2 = N3.frac (19108607911911001733951926174968975925500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a85367d66b9bbe32
  have hBridge2 : q11EdgeS003G001082P08AtanP1 = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1952e698311c73dd
  have hBridge3 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge10 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4371339372767916510025 : Int) * (4371339372767916510025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19108607911911001733951926174968975925500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P08AtanP1 * (q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (19108607911911001733951926174968975925500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19108607911911001733951926174968975925500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19108607911911001733951926174968975925500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P08AtanP1 * (q11EdgeS003G001082P08AtanDown ^ 2)) = q11EdgeS003G001082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08AtanDown ^ 2) 1 q11EdgeS003G001082P08AtanP1 q11EdgeS003G001082P08AtanP2 q11EdgeS003G001082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_463845f5decc2c87 : q11EdgeS003G001082P08AtanP3 = N3.frac (83530210124121085138735123123817332041069644378466184350956265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanP3_exact : (q11EdgeS003G001082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G001082P08AtanP3 = N3.frac (83530210124121085138735123123817332041069644378466184350956265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_463845f5decc2c87
  have hBridge2 : q11EdgeS003G001082P08AtanP2 = N3.frac (19108607911911001733951926174968975925500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a85367d66b9bbe32
  have hBridge3 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge10 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19108607911911001733951926174968975925500625 : Int) * (4371339372767916510025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (83530210124121085138735123123817332041069644378466184350956265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P08AtanP2 * (q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (83530210124121085138735123123817332041069644378466184350956265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83530210124121085138735123123817332041069644378466184350956265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (83530210124121085138735123123817332041069644378466184350956265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P08AtanP2 * (q11EdgeS003G001082P08AtanDown ^ 2)) = q11EdgeS003G001082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08AtanDown ^ 2) 2 q11EdgeS003G001082P08AtanP2 q11EdgeS003G001082P08AtanP3 q11EdgeS003G001082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_03be218af469ba95 : q11EdgeS003G001082P08AtanP4 = N3.frac (365138896331147733802486911760663703179255339042212511903025002325917292770156875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanP4_exact : (q11EdgeS003G001082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G001082P08AtanP4 = N3.frac (365138896331147733802486911760663703179255339042212511903025002325917292770156875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03be218af469ba95
  have hBridge2 : q11EdgeS003G001082P08AtanP3 = N3.frac (83530210124121085138735123123817332041069644378466184350956265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_463845f5decc2c87
  have hBridge3 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge10 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83530210124121085138735123123817332041069644378466184350956265625 : Int) * (4371339372767916510025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (365138896331147733802486911760663703179255339042212511903025002325917292770156875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P08AtanP3 * (q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (365138896331147733802486911760663703179255339042212511903025002325917292770156875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (365138896331147733802486911760663703179255339042212511903025002325917292770156875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (365138896331147733802486911760663703179255339042212511903025002325917292770156875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P08AtanP3 * (q11EdgeS003G001082P08AtanDown ^ 2)) = q11EdgeS003G001082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08AtanDown ^ 2) 3 q11EdgeS003G001082P08AtanP3 q11EdgeS003G001082P08AtanP4 q11EdgeS003G001082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_20970d8b4b188193 : q11EdgeS003G001082P08AtanP5 = N3.frac (1596146034061368625664381553338372558503789436219538580208355796862633568928273611082391974409227558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanP5_exact : (q11EdgeS003G001082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G001082P08AtanP5 = N3.frac (1596146034061368625664381553338372558503789436219538580208355796862633568928273611082391974409227558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20970d8b4b188193
  have hBridge2 : q11EdgeS003G001082P08AtanP4 = N3.frac (365138896331147733802486911760663703179255339042212511903025002325917292770156875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03be218af469ba95
  have hBridge3 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge10 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (365138896331147733802486911760663703179255339042212511903025002325917292770156875390625 : Int) * (4371339372767916510025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1596146034061368625664381553338372558503789436219538580208355796862633568928273611082391974409227558603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P08AtanP4 * (q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (1596146034061368625664381553338372558503789436219538580208355796862633568928273611082391974409227558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1596146034061368625664381553338372558503789436219538580208355796862633568928273611082391974409227558603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1596146034061368625664381553338372558503789436219538580208355796862633568928273611082391974409227558603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P08AtanP4 * (q11EdgeS003G001082P08AtanDown ^ 2)) = q11EdgeS003G001082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08AtanDown ^ 2) 4 q11EdgeS003G001082P08AtanP4 q11EdgeS003G001082P08AtanP5 q11EdgeS003G001082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c734b53c5ce76211 : q11EdgeS003G001082P08AtanP6 = N3.frac (6977296003379820629538891713833768532781579616783611950936936054439508316335269694694885724642567474748388327138550381445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanP6_exact : (q11EdgeS003G001082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G001082P08AtanP6 = N3.frac (6977296003379820629538891713833768532781579616783611950936936054439508316335269694694885724642567474748388327138550381445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c734b53c5ce76211
  have hBridge2 : q11EdgeS003G001082P08AtanP5 = N3.frac (1596146034061368625664381553338372558503789436219538580208355796862633568928273611082391974409227558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20970d8b4b188193
  have hBridge3 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66116105245 : Int) * (-66116105245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4371339372767916510025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P08AtanDown ^ 2) = (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanDown) := pow_two q11EdgeS003G001082P08AtanDown
  have hBridge10 : (q11EdgeS003G001082P08AtanDown ^ 2) = N3.frac (4371339372767916510025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1596146034061368625664381553338372558503789436219538580208355796862633568928273611082391974409227558603515625 : Int) * (4371339372767916510025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6977296003379820629538891713833768532781579616783611950936936054439508316335269694694885724642567474748388327138550381445556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P08AtanP5 * (q11EdgeS003G001082P08AtanDown ^ 2)) = N3.frac (6977296003379820629538891713833768532781579616783611950936936054439508316335269694694885724642567474748388327138550381445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6977296003379820629538891713833768532781579616783611950936936054439508316335269694694885724642567474748388327138550381445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6977296003379820629538891713833768532781579616783611950936936054439508316335269694694885724642567474748388327138550381445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P08AtanP5 * (q11EdgeS003G001082P08AtanDown ^ 2)) = q11EdgeS003G001082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P08AtanDown ^ 2) 5 q11EdgeS003G001082P08AtanP5 q11EdgeS003G001082P08AtanP6 q11EdgeS003G001082P08AtanP5_exact hBridge19
def q11EdgeS003G001082P08AtanSeries : QI := ⟨((-1857201958770290676251543406106907366868877804834800847823696091184371512422017248941846692341237405967914255738042897239155762638024050873877336377558572254705 : Rat) / (9009 * 2 ^ 520)), ((-1857201958742166204183817909514748875209359933312589957934802716797971558183422895990411702048208406175584587639375518291727982098823971145387756624030590777871 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G001082P08AtanShifted : QI := ⟨((2726624542183197246404826005016419799149865620429180604536515703843758486324476724987889110333797213348212899234587128710125409764520044133257351990480911844840501947797815899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2726624542196608039771053373710856423000587845533100187563055371452682871715630572803992830441952694288984864214419979659040053533081374346110789291838862399183477288104410533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G001082P08AtanPositive : QI := ⟨((20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G001082P08AtanValue : QI := ⟨((761894262871 : Rat) / 549755813888), ((95236782859 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_99f47c1b9ed19512 : q11EdgeS003G001082P08AtanSeries.lo = N3.frac (-1857201958770290676251543406106907366868877804834800847823696091184371512422017248941846692341237405967914255738042897239155762638024050873877336377558572254705) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04da5c4041df2bf8 : q11EdgeS003G001082P08AtanSeries.hi = N3.frac (-1857201958742166204183817909514748875209359933312589957934802716797971558183422895990411702048208406175584587639375518291727982098823971145387756624030590777871) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanSeries_exact : atser q11EdgeS003G001082P08AtanRatio = q11EdgeS003G001082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082P08AtanRatio q11EdgeS003G001082P08AtanDown q11EdgeS003G001082P08AtanUp q11EdgeS003G001082P08AtanH0 q11EdgeS003G001082P08AtanP6 q11EdgeS003G001082P08AtanSeries
    q11EdgeS003G001082P08AtanDown_exact q11EdgeS003G001082P08AtanUp_exact q11EdgeS003G001082P08AtanH0_exact q11EdgeS003G001082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P08AtanDown = N3.frac (-66116105245) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082P08AtanUp = N3.frac (-16529026311) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G001082P08AtanH0 = N3.frac (1787346957176658065822047112823696257741841296959511420218740391877927725793857519775408565088747256990207859248917947034793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1bbd37496d557f6
  have hBridge7 : q11EdgeS003G001082P08AtanP6 = N3.frac (6977296003379820629538891713833768532781579616783611950936936054439508316335269694694885724642567474748388327138550381445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c734b53c5ce76211
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-66116105245 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66116105244 rfl
  have hBridge11 : q11EdgeS003G001082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-66116105245 : Int) * (1787346957176658065822047112823696257741841296959511420218740391877927725793857519775408565088747256990207859248917947034793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-118172419530022432737268604352799890906772225229862355562961660670733612711090184952005581452282046408369644756527605638521709664789285 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanH0) = N3.frac (-118172419530022432737268604352799890906772225229862355562961660670733612711090184952005581452282046408369644756527605638521709664789285) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G001082P08AtanDown) = N3.frac (66116105245) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-66116105245) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (66116105245 : Int) * (6977296003379820629538891713833768532781579616783611950936936054439508316335269694694885724642567474748388327138550381445556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (461311636884978096451815520372491862748356150540612056139386240533157581328875443839906082733716081167478322531221886716389318089171142578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G001082P08AtanDown) * q11EdgeS003G001082P08AtanP6) = N3.frac (461311636884978096451815520372491862748356150540612056139386240533157581328875443839906082733716081167478322531221886716389318089171142578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (461311636884978096451815520372491862748356150540612056139386240533157581328875443839906082733716081167478322531221886716389318089171142578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (461311636884978096451815520372491862748356150540612056139386240533157581328875443839906082733716081167478322531221886716389318089171142578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G001082P08AtanDown) * q11EdgeS003G001082P08AtanP6) / (13 : Rat)) = N3.frac (461311636884978096451815520372491862748356150540612056139386240533157581328875443839906082733716081167478322531221886716389318089171142578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-118172419530022432737268604352799890906772225229862355562961660670733612711090184952005581452282046408369644756527605638521709664789285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (461311636884978096451815520372491862748356150540612056139386240533157581328875443839906082733716081167478322531221886716389318089171142578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1857201958770290676251543406106907366868877804834800847823696091184371512422017248941846692341237405967914255738042897239155762638024050873877336377558572254705 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanH0) - (((-q11EdgeS003G001082P08AtanDown) * q11EdgeS003G001082P08AtanP6) / (13 : Rat))) = N3.frac (-1857201958770290676251543406106907366868877804834800847823696091184371512422017248941846692341237405967914255738042897239155762638024050873877336377558572254705) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-118172419530022432737268604352799890906772225229862355562961660670733612711090184952005581452282046408369644756527605638521709664789285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (461311636884978096451815520372491862748356150540612056139386240533157581328875443839906082733716081167478322531221886716389318089171142578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1857201958770290036873614683527265684652566568561079078602071441896061703232687869985438970519872243858083586807554399114200734364489061958282464786354958973455 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanH0) + (((-q11EdgeS003G001082P08AtanDown) * q11EdgeS003G001082P08AtanP6) / (13 : Rat))) = N3.frac (-1857201958770290036873614683527265684652566568561079078602071441896061703232687869985438970519872243858083586807554399114200734364489061958282464786354958973455) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16529026311 : Int) * 1099511627776 - (-66116105245 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G001082P08AtanUp - q11EdgeS003G001082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1857201958770290036873614683527265684652566568561079078602071441896061703232687869985438970519872243858083586807554399114200734364489061958282464786354958973455 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1857201958742166204183817909514748875209359933312589957934802716797971558183422895990411702048208406175584587639375518291727982098823971145387756624030590777871 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanH0) + (((-q11EdgeS003G001082P08AtanDown) * q11EdgeS003G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P08AtanUp - q11EdgeS003G001082P08AtanDown)) = N3.frac (-1857201958742166204183817909514748875209359933312589957934802716797971558183422895990411702048208406175584587639375518291727982098823971145387756624030590777871) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G001082P08AtanSeries.lo = N3.frac (-1857201958770290676251543406106907366868877804834800847823696091184371512422017248941846692341237405967914255738042897239155762638024050873877336377558572254705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99f47c1b9ed19512
  have hBridge53 : q11EdgeS003G001082P08AtanSeries.hi = N3.frac (-1857201958742166204183817909514748875209359933312589957934802716797971558183422895990411702048208406175584587639375518291727982098823971145387756624030590777871) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04da5c4041df2bf8
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1857201958770290676251543406106907366868877804834800847823696091184371512422017248941846692341237405967914255738042897239155762638024050873877336377558572254705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1857201958770290676251543406106907366868877804834800847823696091184371512422017248941846692341237405967914255738042897239155762638024050873877336377558572254705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanH0) - (((-q11EdgeS003G001082P08AtanDown) * q11EdgeS003G001082P08AtanP6) / (13 : Rat))) = q11EdgeS003G001082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1857201958742166204183817909514748875209359933312589957934802716797971558183422895990411702048208406175584587639375518291727982098823971145387756624030590777871 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1857201958742166204183817909514748875209359933312589957934802716797971558183422895990411702048208406175584587639375518291727982098823971145387756624030590777871 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G001082P08AtanDown * q11EdgeS003G001082P08AtanH0) + (((-q11EdgeS003G001082P08AtanDown) * q11EdgeS003G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P08AtanUp - q11EdgeS003G001082P08AtanDown)) = q11EdgeS003G001082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e2e5708a3f72c58b : q11EdgeS003G001082P08AtanShifted.lo = N3.frac (2726624542183197246404826005016419799149865620429180604536515703843758486324476724987889110333797213348212899234587128710125409764520044133257351990480911844840501947797815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4aaf64ccc69511f7 : q11EdgeS003G001082P08AtanShifted.hi = N3.frac (2726624542196608039771053373710856423000587845533100187563055371452682871715630572803992830441952694288984864214419979659040053533081374346110789291838862399183477288104410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanShifted_exact : atanS q11EdgeS003G001082P08AtanReduced = q11EdgeS003G001082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082P08AtanReduced q11EdgeS003G001082P08AtanRatio q11EdgeS003G001082P08AtanIndex q11EdgeS003G001082P08AtanSeries q11EdgeS003G001082P08AtanShifted
    q11EdgeS003G001082P08AtanIndex_exact q11EdgeS003G001082P08AtanRatio_exact q11EdgeS003G001082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G001082P08AtanSeries.lo = N3.frac (-1857201958770290676251543406106907366868877804834800847823696091184371512422017248941846692341237405967914255738042897239155762638024050873877336377558572254705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99f47c1b9ed19512
  have hBridge9 : q11EdgeS003G001082P08AtanSeries.hi = N3.frac (-1857201958742166204183817909514748875209359933312589957934802716797971558183422895990411702048208406175584587639375518291727982098823971145387756624030590777871) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04da5c4041df2bf8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1857201958770290676251543406106907366868877804834800847823696091184371512422017248941846692341237405967914255738042897239155762638024050873877336377558572254705 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2726624542183197246404826005016419799149865620429180604536515703843758486324476724987889110333797213348212899234587128710125409764520044133257351990480911844840501947797815899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G001082P08AtanSeries.lo) = N3.frac (2726624542183197246404826005016419799149865620429180604536515703843758486324476724987889110333797213348212899234587128710125409764520044133257351990480911844840501947797815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1857201958742166204183817909514748875209359933312589957934802716797971558183422895990411702048208406175584587639375518291727982098823971145387756624030590777871 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2726624542196608039771053373710856423000587845533100187563055371452682871715630572803992830441952694288984864214419979659040053533081374346110789291838862399183477288104410533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G001082P08AtanSeries.hi) = N3.frac (2726624542196608039771053373710856423000587845533100187563055371452682871715630572803992830441952694288984864214419979659040053533081374346110789291838862399183477288104410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G001082P08AtanShifted.lo = N3.frac (2726624542183197246404826005016419799149865620429180604536515703843758486324476724987889110333797213348212899234587128710125409764520044133257351990480911844840501947797815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e5708a3f72c58b
  have hBridge21 : q11EdgeS003G001082P08AtanShifted.hi = N3.frac (2726624542196608039771053373710856423000587845533100187563055371452682871715630572803992830441952694288984864214419979659040053533081374346110789291838862399183477288104410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4aaf64ccc69511f7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2726624542183197246404826005016419799149865620429180604536515703843758486324476724987889110333797213348212899234587128710125409764520044133257351990480911844840501947797815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2726624542183197246404826005016419799149865620429180604536515703843758486324476724987889110333797213348212899234587128710125409764520044133257351990480911844840501947797815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G001082P08AtanSeries.lo) = q11EdgeS003G001082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2726624542196608039771053373710856423000587845533100187563055371452682871715630572803992830441952694288984864214419979659040053533081374346110789291838862399183477288104410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2726624542196608039771053373710856423000587845533100187563055371452682871715630572803992830441952694288984864214419979659040053533081374346110789291838862399183477288104410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G001082P08AtanSeries.hi) = q11EdgeS003G001082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G001082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c79aac7659b40166 : q11EdgeS003G001082P08AtanPositive.lo = N3.frac (20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b0d748003f50b70 : q11EdgeS003G001082P08AtanPositive.hi = N3.frac (20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P08AtanPositive_exact : atanP q11EdgeS003G001082P08AtanMagnitude = q11EdgeS003G001082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082P08AtanMagnitude q11EdgeS003G001082P08AtanReduced q11EdgeS003G001082P08AtanShifted q11EdgeS003G001082P08AtanPositive
    q11EdgeS003G001082P08AtanReduced_exact q11EdgeS003G001082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P08AtanMagnitude = N3.frac (5720847820843704015911) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (5720847820843704015911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4650730442993704015910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082P08AtanShifted.lo = N3.frac (2726624542183197246404826005016419799149865620429180604536515703843758486324476724987889110333797213348212899234587128710125409764520044133257351990480911844840501947797815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e5708a3f72c58b
  have hBridge24 : q11EdgeS003G001082P08AtanShifted.hi = N3.frac (2726624542196608039771053373710856423000587845533100187563055371452682871715630572803992830441952694288984864214419979659040053533081374346110789291838862399183477288104410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4aaf64ccc69511f7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2726624542196608039771053373710856423000587845533100187563055371452682871715630572803992830441952694288984864214419979659040053533081374346110789291838862399183477288104410533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P08AtanShifted.hi) = N3.frac (20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2726624542183197246404826005016419799149865620429180604536515703843758486324476724987889110333797213348212899234587128710125409764520044133257351990480911844840501947797815899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P08AtanShifted.lo) = N3.frac (20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082P08AtanPositive.lo = N3.frac (20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c79aac7659b40166
  have hBridge46 : q11EdgeS003G001082P08AtanPositive.hi = N3.frac (20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b0d748003f50b70
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P08AtanShifted.hi) = q11EdgeS003G001082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P08AtanShifted.lo) = q11EdgeS003G001082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082P08AtanValue_exact : atanI q11EdgeS003G001082P08AtanArgument = q11EdgeS003G001082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082P08AtanArgument q11EdgeS003G001082P08AtanMagnitude q11EdgeS003G001082P08AtanPositive q11EdgeS003G001082P08AtanValue
    q11EdgeS003G001082P08AtanMagnitude_exact q11EdgeS003G001082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P08AtanArgument = N3.frac (5720847820843704015911) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (5720847820843704015911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5720847820843704015911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P08AtanPositive.lo = N3.frac (20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c79aac7659b40166
  have hBridge10 : q11EdgeS003G001082P08AtanPositive.hi = N3.frac (20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b0d748003f50b70
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1523788525742 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3981671527455162432657048558830128287806437047185083809126644841451560437561312702405733432255035800435412489305744168674236213714230903833498043755925929672957197164899991552 rfl
  have hInt13 : (20434748436263888890201915254154542033928844968398826370324726955219934282469071079804613117257934657197691961783433114751189161926650721060992982686776081744301442444041601627 : Int) * 1099511627776 < ((1523788525742 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10763316465813008620817364430529792093353427049215901535100841126137474248343543830065956698626999475450756579346850171186782918396709849175220308770418262327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G001082P08AtanPositive.lo) = N3.frac (1523788525742) 1099511627776 := root129_rdn_cert (1523788525742 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1523788525744 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3982006859116656786603264240327909695363905575212111683785525534999861342106529700640047370865802667771233844020350987062039765955588093545512852271103526813317128443444330495 rfl
  have hInt17 : (20434748436277299683641867562815319513046939258449545555257065943310863594581362357458662010795614420800822377417676142079534651038475022973151515648688736063688009546979917221 : Int) * 1099511627776 ≤ (1523788525744 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10762981134151514266871148749032010685795958521188873660441960432589173343798326831831642760016232608114935224632243352798979366155352659463205500255240665186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G001082P08AtanPositive.hi) = N3.frac (1523788525744) 1099511627776 := root129_rup_cert (1523788525744 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082P08AtanValue.lo = N3.frac (761894262871) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G001082P08AtanValue.hi = N3.frac (95236782859) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1523788525742 : Int) * 549755813888 = (761894262871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082P08AtanPositive.lo) = q11EdgeS003G001082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1523788525744 : Int) * 68719476736 = (95236782859 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082P08AtanPositive.hi) = q11EdgeS003G001082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082P08 : EV := ⟨⟨((-372634744165 : Rat) / 549755813888), ((-745269488303 : Rat) / 1099511627776)⟩, ⟨((19678242805 : Rat) / 137438953472), ((314851884925 : Rat) / 2199023255552)⟩, ⟨((761894262871 : Rat) / 549755813888), ((95236782859 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G001082P08AtU_exact : edge q11EdgeS003G001082P08U q11EdgeS003G001082Y = q11EdgeS003G001082P08 := by
  refine q11Edge082_exact q11EdgeS003G001082P08U q11EdgeS003G001082Y q11EdgeS003G001082P08LogArgument q11EdgeS003G001082P08AtanArgument q11EdgeS003G001082P08LogValue q11EdgeS003G001082P08AtanValue q11EdgeS003G001082P08
    q11EdgeS003G001082P08LogArgument_exact q11EdgeS003G001082P08AtanArgument_exact q11EdgeS003G001082P08LogValue_exact q11EdgeS003G001082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P08U = N3.frac (5720847820843704015911) (5043673888841805445000) := rfl
  have hBridge5 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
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
  have hInt17 : 0 < (5043673888841805445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5043673888841805444999 rfl
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (5720847820843704015911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5720847820843704015911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082P08LogValue.lo = N3.frac (19678242805) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G001082P08LogValue.hi = N3.frac (314851884925) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (19678242805 : Int) * (137438953472 : Int) = (19678242805 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.lo) = N3.frac (19678242805) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (314851884925 : Int) * (2199023255552 : Int) = (314851884925 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.hi) = N3.frac (314851884925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082P08AtanValue.lo = N3.frac (761894262871) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G001082P08AtanValue.hi = N3.frac (95236782859) (68719476736) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((19678242805 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117760710667 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.lo) - (1 : Rat)) = N3.frac (-117760710667) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (693197260936470198523831255040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5720847820843704015911 : Int) * (-117760710667 : Int) * (693197260936470198523831255040000 : Int) = (-673691105000312880446281235422637 : Int) * 5043673888841805445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.lo) - (1 : Rat))) = N3.frac (-673691105000312880446281235422637) (693197260936470198523831255040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (761894262871 : Int) * (4332482880852938740773945344 : Int) = (1273931704347614270011484375 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082P08AtanValue.lo) = N3.frac (1273931704347614270011484375) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (693197260936470198523831255040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (18735061106391086446590033920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-673691105000312880446281235422637 : Int) * 4332482880852938740773945344 + (1273931704347614270011484375 : Int) * 693197260936470198523831255040000) * (18735061106391086446590033920000 : Int) = (-12698973846072826952552533389801 : Int) * 693197260936470198523831255040000 * 4332482880852938740773945344 := rfl
  have hBridge57 : ((q11EdgeS003G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P08AtanValue.lo)) = N3.frac (-12698973846072826952552533389801) (18735061106391086446590033920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((314851884925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884171370627 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1884171370627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5720847820843704015911 : Int) * (-1884171370627 : Int) * (11091156174983523176381300080640000 : Int) = (-10779057679747567935202533086046197 : Int) * 5043673888841805445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10779057679747567935202533086046197) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (541560360106617342596743168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (95236782859 : Int) * (541560360106617342596743168 : Int) = (159241463043660791051796875 : Int) * 1008734777768361089 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082P08AtanValue.hi) = N3.frac (159241463043660791051796875) (541560360106617342596743168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (541560360106617342596743168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10779057679747567935202533086046197 : Int) * 541560360106617342596743168 + (159241463043660791051796875 : Int) * 11091156174983523176381300080640000) * (11091156174983523176381300080640000 : Int) = (-7517792516613394934461733086046197 : Int) * 11091156174983523176381300080640000 * 541560360106617342596743168 := rfl
  have hBridge77 : ((q11EdgeS003G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P08AtanValue.hi)) = N3.frac (-7517792516613394934461733086046197) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18735061106391086446590033920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-745269488330 : Int) * 18735061106391086446590033920000 ≤ (-12698973846072826952552533389801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10983461279950947263055526887424 rfl
  have hInt80 : (-12698973846072826952552533389801 : Int) * 1099511627776 < ((-745269488330 : Int)+1) * 18735061106391086446590033920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7751599826440139183534507032575 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P08AtanValue.lo))) = N3.frac (-745269488330) 1099511627776 := root129_rdn_cert (-745269488330 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11091156174983523176381300080640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-745269488303 : Int)-1) * 11091156174983523176381300080640000 < (-7517792516613394934461733086046197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5894816017243265672156801430192127 rfl
  have hInt84 : (-7517792516613394934461733086046197 : Int) * 1099511627776 ≤ (-745269488303 : Int) * 11091156174983523176381300080640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5196340157740257504224498650447872 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P08AtanValue.hi))) = N3.frac (-745269488303) 1099511627776 := root129_rup_cert (-745269488303 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082P08.g.lo = N3.frac (-372634744165) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-745269488330 : Int) * 549755813888 = (-372634744165 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P08AtanValue.lo))) = q11EdgeS003G001082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082P08.g.hi = N3.frac (-745269488303) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-745269488303 : Int) * 1099511627776 = (-745269488303 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P08AtanValue.hi))) = q11EdgeS003G001082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082P08.l.lo = N3.frac (19678242805) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19678242805 : Int) * 137438953472 = (19678242805 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.lo) = q11EdgeS003G001082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082P08.l.hi = N3.frac (314851884925) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (314851884925 : Int) * 2199023255552 = (314851884925 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P08LogValue.hi) = q11EdgeS003G001082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082P08.a.lo = N3.frac (761894262871) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (761894262871 : Int) * 549755813888 = (761894262871 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G001082P08AtanValue.lo = q11EdgeS003G001082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082P08.a.hi = N3.frac (95236782859) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (95236782859 : Int) * 68719476736 = (95236782859 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G001082P08AtanValue.hi = q11EdgeS003G001082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082P08_exact : edge (q11EdgeS003G001082X - pinnedEdge 8) q11EdgeS003G001082Y = q11EdgeS003G001082P08 := by
  rw [q11EdgeS003G001082P08U_exact]
  exact q11EdgeS003G001082P08AtU_exact

end Li2Lean.P0.Q11Data
end
