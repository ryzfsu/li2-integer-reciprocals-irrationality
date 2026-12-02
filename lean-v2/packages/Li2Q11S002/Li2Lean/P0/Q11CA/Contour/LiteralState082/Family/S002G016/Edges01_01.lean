/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G016.Coordinates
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
def q11EdgeS002G016082P01U : Rat := ((79238762956004213183 : Rat) / 39277274455437522500)
def q11EdgeS002G016082P01LogArgument : Rat := ((6322777598616572105185695140646910991489 : Rat) / 1542704288647764929650666900938006250000)
def q11EdgeS002G016082P01AtanArgument : Rat := ((79238762956004213183 : Rat) / 6632951365625000000)
theorem q11EdgeS002G016082P01U_exact : q11EdgeS002G016082X - pinnedEdge 1 = q11EdgeS002G016082P01U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 32 - (12 : Int) * 78554548910875045000) * (39277274455437522500 : Int) = (79238762956004213183 : Int) * 78554548910875045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G016082X - pinnedEdge 1) = N3.frac (79238762956004213183) (39277274455437522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082P01U = N3.frac (79238762956004213183) (39277274455437522500) := rfl
  have hInt9 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79238762956004213183 : Int) * 39277274455437522500 = (79238762956004213183 : Int) * 39277274455437522500 := rfl
  have hBridge12 : (q11EdgeS002G016082X - pinnedEdge 1) = q11EdgeS002G016082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082P01LogArgument_exact : q11EdgeS002G016082P01U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082P01LogArgument := by
  have hBridge1 : q11EdgeS002G016082P01U = N3.frac (79238762956004213183) (39277274455437522500) := rfl
  have hInt2 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79238762956004213183 : Int) * (79238762956004213183 : Int) * (1542704288647764929650666900938006250000 : Int) = (6278781554797825552754054515646910991489 : Int) * 39277274455437522500 * 39277274455437522500 := rfl
  have hBridge6 : (q11EdgeS002G016082P01U * q11EdgeS002G016082P01U) = N3.frac (6278781554797825552754054515646910991489) (1542704288647764929650666900938006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01U ^ 2) = (q11EdgeS002G016082P01U * q11EdgeS002G016082P01U) := pow_two q11EdgeS002G016082P01U
  have hBridge8 : (q11EdgeS002G016082P01U ^ 2) = N3.frac (6278781554797825552754054515646910991489) (1542704288647764929650666900938006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt10 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653180546250000 : Int) * (2653180546250000 : Int) * (246832686183642388744106704150081 : Int) = (7039367010999448389062500000000 : Int) * 15710909782175009 * 15710909782175009 := rfl
  have hBridge14 : (q11EdgeS002G016082Y * q11EdgeS002G016082Y) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G016082Y ^ 2) = (q11EdgeS002G016082Y * q11EdgeS002G016082Y) := pow_two q11EdgeS002G016082Y
  have hBridge16 : (q11EdgeS002G016082Y ^ 2) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := hBridge15.trans hBridge14
  have hInt17 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6278781554797825552754054515646910991489 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 1542704288647764929650666900938006250000) * (1542704288647764929650666900938006250000 : Int) = (6322777598616572105185695140646910991489 : Int) * 1542704288647764929650666900938006250000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082P01U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (6322777598616572105185695140646910991489) (1542704288647764929650666900938006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082P01LogArgument = N3.frac (6322777598616572105185695140646910991489) (1542704288647764929650666900938006250000) := rfl
  have hInt23 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6322777598616572105185695140646910991489 : Int) * 1542704288647764929650666900938006250000 = (6322777598616572105185695140646910991489 : Int) * 1542704288647764929650666900938006250000 := rfl
  have hBridge26 : ((q11EdgeS002G016082P01U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082P01AtanArgument_exact : q11EdgeS002G016082P01U / q11EdgeS002G016082Y = q11EdgeS002G016082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G016082P01U = N3.frac (79238762956004213183) (39277274455437522500) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6632951365625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79238762956004213183 : Int) * 15710909782175009 * (6632951365625000000 : Int) = (79238762956004213183 : Int) * 39277274455437522500 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082P01U / q11EdgeS002G016082Y) = N3.frac (79238762956004213183) (6632951365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082P01AtanArgument = N3.frac (79238762956004213183) (6632951365625000000) := rfl
  have hInt10 : (6632951365625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6632951365625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79238762956004213183 : Int) * 6632951365625000000 = (79238762956004213183 : Int) * 6632951365625000000 := rfl
  have hBridge13 : (q11EdgeS002G016082P01U / q11EdgeS002G016082Y) = q11EdgeS002G016082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082P01LogK : Int := 2
def q11EdgeS002G016082P01LogDown : Rat := ((1126587827083 : Rat) / 1099511627776)
def q11EdgeS002G016082P01LogUp : Rat := ((281646956771 : Rat) / 274877906944)
def q11EdgeS002G016082P01LogY : Rat := ((27076199307 : Rat) / 2226099454859)
theorem q11EdgeS002G016082P01LogK_exact : logRed q11EdgeS002G016082P01LogArgument = q11EdgeS002G016082P01LogK := by
  have hBridge1 : q11EdgeS002G016082P01LogArgument = N3.frac (6322777598616572105185695140646910991489) (1542704288647764929650666900938006250000) := rfl
  have hInt2 : (1542704288647764929650666900938006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-91998836479835887753876545419130770591 : Int) * 6322777598616572105185695140646910991489 + (377057474121217220530129019041071703106 : Int) * 1542704288647764929650666900938006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082P01LogArgument.num = (6322777598616572105185695140646910991489 : Int) ∧ q11EdgeS002G016082P01LogArgument.den = (1542704288647764929650666900938006250000 : Nat) := N3.canonical hInt2 (-91998836479835887753876545419130770591) (377057474121217220530129019041071703106) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6322777598616572105185695140646910991489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6322777598616572105185695140646910991489 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6322777598616572105185695140646910991489 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1542704288647764929650666900938006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1542704288647764929650666900938006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1542704288647764929650666900938006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6322777598616572105185695140646910991489 : Int) * 1 * (6170817154591059718602667603752025000000 : Int) = (6322777598616572105185695140646910991489 : Int) * 1542704288647764929650666900938006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082P01LogArgument / pow2z (2 : Int)) = N3.frac (6322777598616572105185695140646910991489) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6322777598616572105185695140646910991489 : Int) * 3 ≤ (4 : Int) * 6170817154591059718602667603752025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5714935822514522558853584993067367025533 rfl
  have hBridge42 : (q11EdgeS002G016082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt45 : (2 : Int) * 6170817154591059718602667603752025000000 ≤ (6322777598616572105185695140646910991489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6626698486667596878351750214436682974467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G016082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G016082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6322777598616572105185695140646910991489 : Int) - (Nat.log2 1542704288647764929650666900938006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G016082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G016082P01LogDown_exact : rdn (q11EdgeS002G016082P01LogArgument / pow2z q11EdgeS002G016082P01LogK) = q11EdgeS002G016082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P01LogArgument = N3.frac (6322777598616572105185695140646910991489) (1542704288647764929650666900938006250000) := rfl
  have hInt10 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6322777598616572105185695140646910991489 : Int) * 1 * (6170817154591059718602667603752025000000 : Int) = (6322777598616572105185695140646910991489 : Int) * 1542704288647764929650666900938006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P01LogArgument / pow2z q11EdgeS002G016082P01LogK) = N3.frac (6322777598616572105185695140646910991489) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6170817154591059718602667603752025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1126587827083 : Int) * 6170817154591059718602667603752025000000 ≤ (6322777598616572105185695140646910991489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3292695223130026084466063207163396998464 rfl
  have hInt18 : (6322777598616572105185695140646910991489 : Int) * 1099511627776 < ((1126587827083 : Int)+1) * 6170817154591059718602667603752025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2878121931461033634136604396588628001535 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082P01LogArgument / pow2z q11EdgeS002G016082P01LogK)) = N3.frac (1126587827083) 1099511627776 := root129_rdn_cert (1126587827083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P01LogDown = N3.frac (1126587827083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126587827083 : Int) * 1099511627776 = (1126587827083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082P01LogArgument / pow2z q11EdgeS002G016082P01LogK)) = q11EdgeS002G016082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P01LogUp_exact : rup (q11EdgeS002G016082P01LogArgument / pow2z q11EdgeS002G016082P01LogK) = q11EdgeS002G016082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P01LogArgument = N3.frac (6322777598616572105185695140646910991489) (1542704288647764929650666900938006250000) := rfl
  have hInt10 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6322777598616572105185695140646910991489 : Int) * 1 * (6170817154591059718602667603752025000000 : Int) = (6322777598616572105185695140646910991489 : Int) * 1542704288647764929650666900938006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P01LogArgument / pow2z q11EdgeS002G016082P01LogK) = N3.frac (6322777598616572105185695140646910991489) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6170817154591059718602667603752025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1126587827084 : Int)-1) * 6170817154591059718602667603752025000000 < (6322777598616572105185695140646910991489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3292695223130026084466063207163396998463 rfl
  have hInt18 : (6322777598616572105185695140646910991489 : Int) * 1099511627776 ≤ (1126587827084 : Int) * 6170817154591059718602667603752025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2878121931461033634136604396588628001536 rfl
  have hBridge19 : (rup (q11EdgeS002G016082P01LogArgument / pow2z q11EdgeS002G016082P01LogK)) = N3.frac (1126587827084) 1099511627776 := root129_rup_cert (1126587827084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P01LogUp = N3.frac (281646956771) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126587827084 : Int) * 274877906944 = (281646956771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082P01LogArgument / pow2z q11EdgeS002G016082P01LogK)) = q11EdgeS002G016082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P01LogY_exact : logCoordinate q11EdgeS002G016082P01LogDown = q11EdgeS002G016082P01LogY := by
  have hBridge1 : q11EdgeS002G016082P01LogDown = N3.frac (1126587827083) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1126587827083 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (27076199307 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082P01LogDown - (1 : Rat)) = N3.frac (27076199307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1126587827083 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2226099454859 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082P01LogDown + (1 : Rat)) = N3.frac (2226099454859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27076199307 : Int) * 1099511627776 * (2226099454859 : Int) = (27076199307 : Int) * 1099511627776 * (2226099454859 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082P01LogDown - (1 : Rat)) / (q11EdgeS002G016082P01LogDown + (1 : Rat))) = N3.frac (27076199307) (2226099454859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082P01LogDown = ((q11EdgeS002G016082P01LogDown - (1 : Rat)) / (q11EdgeS002G016082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082P01LogDown = N3.frac (27076199307) (2226099454859) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt23 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27076199307 : Int) * 2226099454859 = (27076199307 : Int) * 2226099454859 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082P01LogDown = q11EdgeS002G016082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082P01LogH0 : Rat := ((164372719439026839002199288954373628950555983469046493407041087245068317117199025090473776937265154840395761473776757416289396 : Rat) / 164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055)
def q11EdgeS002G016082P01LogH1 : Rat := ((33170937648606807359902530350247644847456641895376600896829226077789070178026563697882274002187084727 : Rat) / 99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965)
def q11EdgeS002G016082P01LogH2 : Rat := ((1338769964567219221187316463106165639975295055567743401486509117922886850976 : Rat) / 6693142466437178721891671668857142170001976418845287365402943545055938466255)
def q11EdgeS002G016082P01LogH3 : Rat := ((38594273788649778137467869850596831656951698744705 : Rat) / 270128830486987705338485813400159051106094837375771)
def q11EdgeS002G016082P01LogH4 : Rat := ((54517304697279118251330932 : Rat) / 490596359509430160892278219)
def q11EdgeS002G016082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P01LogP1 : Rat := ((733120568912387280249 : Rat) / 4955518782923536978709881)
def q11EdgeS002G016082P01LogP2 : Rat := ((537465768562422387096694672024167265502001 : Rat) / 24557166407907973212589619400014459191463167034161)
def q11EdgeS002G016082P01LogP3 : Rat := ((394027210019416574689851717223234738597532817226994176057278249 : Rat) / 121693499389766885852575848524675312181854116706277952098235337182835244841)
def q11EdgeS002G016082P01LogP4 : Rat := ((288869452376395384758955525829498613336364155903193587015063860799188207646535004001 : Rat) / 603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921)
def q11EdgeS002G016082P01LogP5 : Rat := ((211776137267592748267781433129360033221893574547872007541206457175386430876350541686790529997248723276249 : Rat) / 2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401)
def q11EdgeS002G016082P01LogP6 : Rat := ((155257442235685417505974778275046852758209753109330032563371232100767953082010563341380259792952730919517499872236445808506001 : Rat) / 14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281)
theorem q11EdgeS002G016082P01LogH6_exact : hsum (q11EdgeS002G016082P01LogY ^ 2) 6 0 = q11EdgeS002G016082P01LogH6 := by
  have hBridge1 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt2 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge6 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge8 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082P01LogH5_exact : hsum (q11EdgeS002G016082P01LogY ^ 2) 5 1 = q11EdgeS002G016082P01LogH5 := by
  have hBridge1 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt2 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge6 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge8 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733120568912387280249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4955518782923536978709881 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH6)) = q11EdgeS002G016082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 5 0 q11EdgeS002G016082P01LogH6 q11EdgeS002G016082P01LogH5 q11EdgeS002G016082P01LogH6_exact hBridge32
theorem q11EdgeS002G016082P01LogH4_exact : hsum (q11EdgeS002G016082P01LogY ^ 2) 4 2 = q11EdgeS002G016082P01LogH4 := by
  have hBridge1 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt2 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge6 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge8 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P01LogH4 = N3.frac (54517304697279118251330932) (490596359509430160892278219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54510706612158906765808691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733120568912387280249 : Int) * (1 : Int) * (54510706612158906765808691 : Int) = (733120568912387280249 : Int) * 4955518782923536978709881 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH5) = N3.frac (733120568912387280249) (54510706612158906765808691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54510706612158906765808691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490596359509430160892278219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54510706612158906765808691 + (733120568912387280249 : Int) * 9) * (490596359509430160892278219 : Int) = (54517304697279118251330932 : Int) * 9 * 54510706612158906765808691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH5)) = N3.frac (54517304697279118251330932) (490596359509430160892278219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490596359509430160892278219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490596359509430160892278219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54517304697279118251330932 : Int) * 490596359509430160892278219 = (54517304697279118251330932 : Int) * 490596359509430160892278219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH5)) = q11EdgeS002G016082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 4 1 q11EdgeS002G016082P01LogH5 q11EdgeS002G016082P01LogH4 q11EdgeS002G016082P01LogH5_exact hBridge32
theorem q11EdgeS002G016082P01LogH3_exact : hsum (q11EdgeS002G016082P01LogY ^ 2) 3 3 = q11EdgeS002G016082P01LogH3 := by
  have hBridge1 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt2 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge6 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge8 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P01LogH3 = N3.frac (38594273788649778137467869850596831656951698744705) (270128830486987705338485813400159051106094837375771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P01LogH4 = N3.frac (54517304697279118251330932) (490596359509430160892278219) := rfl
  have hInt19 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490596359509430160892278219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270128830486987705338485813400159051106094837375771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733120568912387280249 : Int) * (54517304697279118251330932 : Int) * (270128830486987705338485813400159051106094837375771 : Int) = (4440861937248803398467936288395784652436262452 : Int) * 4955518782923536978709881 * 490596359509430160892278219 := rfl
  have hBridge23 : ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH4) = N3.frac (4440861937248803398467936288395784652436262452) (270128830486987705338485813400159051106094837375771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270128830486987705338485813400159051106094837375771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (270128830486987705338485813400159051106094837375771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 270128830486987705338485813400159051106094837375771 + (4440861937248803398467936288395784652436262452 : Int) * 7) * (270128830486987705338485813400159051106094837375771 : Int) = (38594273788649778137467869850596831656951698744705 : Int) * 7 * 270128830486987705338485813400159051106094837375771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH4)) = N3.frac (38594273788649778137467869850596831656951698744705) (270128830486987705338485813400159051106094837375771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (270128830486987705338485813400159051106094837375771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (270128830486987705338485813400159051106094837375771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38594273788649778137467869850596831656951698744705 : Int) * 270128830486987705338485813400159051106094837375771 = (38594273788649778137467869850596831656951698744705 : Int) * 270128830486987705338485813400159051106094837375771 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH4)) = q11EdgeS002G016082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 3 2 q11EdgeS002G016082P01LogH4 q11EdgeS002G016082P01LogH3 q11EdgeS002G016082P01LogH4_exact hBridge32
theorem q11EdgeS002G016082P01LogH2_exact : hsum (q11EdgeS002G016082P01LogY ^ 2) 2 4 = q11EdgeS002G016082P01LogH2 := by
  have hBridge1 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt2 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge6 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge8 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P01LogH2 = N3.frac (1338769964567219221187316463106165639975295055567743401486509117922886850976) (6693142466437178721891671668857142170001976418845287365402943545055938466255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P01LogH3 = N3.frac (38594273788649778137467869850596831656951698744705) (270128830486987705338485813400159051106094837375771) := rfl
  have hInt19 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (270128830486987705338485813400159051106094837375771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1338628493287435744378334333771428434000395283769057473080588709011187693251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733120568912387280249 : Int) * (38594273788649778137467869850596831656951698744705 : Int) * (1338628493287435744378334333771428434000395283769057473080588709011187693251 : Int) = (28294255956695361796425866947441194979954359737185681184081782339831545 : Int) * 4955518782923536978709881 * 270128830486987705338485813400159051106094837375771 := rfl
  have hBridge23 : ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH3) = N3.frac (28294255956695361796425866947441194979954359737185681184081782339831545) (1338628493287435744378334333771428434000395283769057473080588709011187693251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1338628493287435744378334333771428434000395283769057473080588709011187693251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6693142466437178721891671668857142170001976418845287365402943545055938466255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1338628493287435744378334333771428434000395283769057473080588709011187693251 + (28294255956695361796425866947441194979954359737185681184081782339831545 : Int) * 5) * (6693142466437178721891671668857142170001976418845287365402943545055938466255 : Int) = (1338769964567219221187316463106165639975295055567743401486509117922886850976 : Int) * 5 * 1338628493287435744378334333771428434000395283769057473080588709011187693251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH3)) = N3.frac (1338769964567219221187316463106165639975295055567743401486509117922886850976) (6693142466437178721891671668857142170001976418845287365402943545055938466255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6693142466437178721891671668857142170001976418845287365402943545055938466255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6693142466437178721891671668857142170001976418845287365402943545055938466255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1338769964567219221187316463106165639975295055567743401486509117922886850976 : Int) * 6693142466437178721891671668857142170001976418845287365402943545055938466255 = (1338769964567219221187316463106165639975295055567743401486509117922886850976 : Int) * 6693142466437178721891671668857142170001976418845287365402943545055938466255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH3)) = q11EdgeS002G016082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 2 3 q11EdgeS002G016082P01LogH3 q11EdgeS002G016082P01LogH2 q11EdgeS002G016082P01LogH3_exact hBridge32
theorem q11EdgeS002G016082P01LogH1_exact : hsum (q11EdgeS002G016082P01LogY ^ 2) 1 5 = q11EdgeS002G016082P01LogH1 := by
  have hBridge1 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt2 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge6 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge8 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P01LogH1 = N3.frac (33170937648606807359902530350247644847456641895376600896829226077789070178026563697882274002187084727) (99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P01LogH2 = N3.frac (1338769964567219221187316463106165639975295055567743401486509117922886850976) (6693142466437178721891671668857142170001976418845287365402943545055938466255) := rfl
  have hInt19 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6693142466437178721891671668857142170001976418845287365402943545055938466255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33167993209212608350953126655277480262988754690068884788112395700782493984308100920196952331753565655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733120568912387280249 : Int) * (1338769964567219221187316463106165639975295055567743401486509117922886850976 : Int) * (33167993209212608350953126655277480262988754690068884788112395700782493984308100920196952331753565655 : Int) = (981479798066336316467898323388194822629068435905369572276792335525397906154259228440556811173024 : Int) * 4955518782923536978709881 * 6693142466437178721891671668857142170001976418845287365402943545055938466255 := rfl
  have hBridge23 : ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH2) = N3.frac (981479798066336316467898323388194822629068435905369572276792335525397906154259228440556811173024) (33167993209212608350953126655277480262988754690068884788112395700782493984308100920196952331753565655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33167993209212608350953126655277480262988754690068884788112395700782493984308100920196952331753565655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33167993209212608350953126655277480262988754690068884788112395700782493984308100920196952331753565655 + (981479798066336316467898323388194822629068435905369572276792335525397906154259228440556811173024 : Int) * 3) * (99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965 : Int) = (33170937648606807359902530350247644847456641895376600896829226077789070178026563697882274002187084727 : Int) * 3 * 33167993209212608350953126655277480262988754690068884788112395700782493984308100920196952331753565655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH2)) = N3.frac (33170937648606807359902530350247644847456641895376600896829226077789070178026563697882274002187084727) (99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33170937648606807359902530350247644847456641895376600896829226077789070178026563697882274002187084727 : Int) * 99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965 = (33170937648606807359902530350247644847456641895376600896829226077789070178026563697882274002187084727 : Int) * 99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH2)) = q11EdgeS002G016082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 1 4 q11EdgeS002G016082P01LogH2 q11EdgeS002G016082P01LogH1 q11EdgeS002G016082P01LogH2_exact hBridge32
theorem q11EdgeS002G016082P01LogH0_exact : hsum (q11EdgeS002G016082P01LogY ^ 2) 0 6 = q11EdgeS002G016082P01LogH0 := by
  have hBridge1 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt2 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge6 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge8 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P01LogH0 = N3.frac (164372719439026839002199288954373628950555983469046493407041087245068317117199025090473776937265154840395761473776757416289396) (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P01LogH1 = N3.frac (33170937648606807359902530350247644847456641895376600896829226077789070178026563697882274002187084727) (99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965) := rfl
  have hInt19 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733120568912387280249 : Int) * (33170937648606807359902530350247644847456641895376600896829226077789070178026563697882274002187084727 : Int) * (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 : Int) = (8106098893434649534959949235366446031741770909233244735755385640333829047345403648035961269333730965055079815913885552341 : Int) * 4955518782923536978709881 * 99503979627637825052859379965832440788966264070206654364337187102347481952924302760590856995260696965 := rfl
  have hBridge23 : ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH1) = N3.frac (8106098893434649534959949235366446031741770909233244735755385640333829047345403648035961269333730965055079815913885552341) (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 + (8106098893434649534959949235366446031741770909233244735755385640333829047345403648035961269333730965055079815913885552341 : Int) * 1) * (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 : Int) = (164372719439026839002199288954373628950555983469046493407041087245068317117199025090473776937265154840395761473776757416289396 : Int) * 1 * 164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH1)) = N3.frac (164372719439026839002199288954373628950555983469046493407041087245068317117199025090473776937265154840395761473776757416289396) (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164372719439026839002199288954373628950555983469046493407041087245068317117199025090473776937265154840395761473776757416289396 : Int) * 164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 = (164372719439026839002199288954373628950555983469046493407041087245068317117199025090473776937265154840395761473776757416289396 : Int) * 164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P01LogY ^ 2) * q11EdgeS002G016082P01LogH1)) = q11EdgeS002G016082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 0 5 q11EdgeS002G016082P01LogH1 q11EdgeS002G016082P01LogH0 q11EdgeS002G016082P01LogH1_exact hBridge32
theorem q11EdgeS002G016082P01LogP0_exact : (q11EdgeS002G016082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P01LogP0 := by
  have hBridge1 : q11EdgeS002G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082P01LogP1_exact : (q11EdgeS002G016082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P01LogP1 := by
  have hBridge1 : q11EdgeS002G016082P01LogP1 = N3.frac (733120568912387280249) (4955518782923536978709881) := rfl
  have hBridge2 : q11EdgeS002G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt4 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge8 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge10 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (733120568912387280249 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 1 * 4955518782923536978709881 := rfl
  have hBridge15 : (q11EdgeS002G016082P01LogP0 * (q11EdgeS002G016082P01LogY ^ 2)) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (733120568912387280249 : Int) * 4955518782923536978709881 = (733120568912387280249 : Int) * 4955518782923536978709881 := rfl
  have hBridge19 : (q11EdgeS002G016082P01LogP0 * (q11EdgeS002G016082P01LogY ^ 2)) = q11EdgeS002G016082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 0 q11EdgeS002G016082P01LogP0 q11EdgeS002G016082P01LogP1 q11EdgeS002G016082P01LogP0_exact hBridge19
theorem q11EdgeS002G016082P01LogP2_exact : (q11EdgeS002G016082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P01LogP2 := by
  have hBridge1 : q11EdgeS002G016082P01LogP2 = N3.frac (537465768562422387096694672024167265502001) (24557166407907973212589619400014459191463167034161) := rfl
  have hBridge2 : q11EdgeS002G016082P01LogP1 = N3.frac (733120568912387280249) (4955518782923536978709881) := rfl
  have hBridge3 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt4 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge8 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge10 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge9.trans hBridge8
  have hInt11 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24557166407907973212589619400014459191463167034161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (733120568912387280249 : Int) * (733120568912387280249 : Int) * (24557166407907973212589619400014459191463167034161 : Int) = (537465768562422387096694672024167265502001 : Int) * 4955518782923536978709881 * 4955518782923536978709881 := rfl
  have hBridge15 : (q11EdgeS002G016082P01LogP1 * (q11EdgeS002G016082P01LogY ^ 2)) = N3.frac (537465768562422387096694672024167265502001) (24557166407907973212589619400014459191463167034161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24557166407907973212589619400014459191463167034161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24557166407907973212589619400014459191463167034161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (537465768562422387096694672024167265502001 : Int) * 24557166407907973212589619400014459191463167034161 = (537465768562422387096694672024167265502001 : Int) * 24557166407907973212589619400014459191463167034161 := rfl
  have hBridge19 : (q11EdgeS002G016082P01LogP1 * (q11EdgeS002G016082P01LogY ^ 2)) = q11EdgeS002G016082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 1 q11EdgeS002G016082P01LogP1 q11EdgeS002G016082P01LogP2 q11EdgeS002G016082P01LogP1_exact hBridge19
theorem q11EdgeS002G016082P01LogP3_exact : (q11EdgeS002G016082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P01LogP3 := by
  have hBridge1 : q11EdgeS002G016082P01LogP3 = N3.frac (394027210019416574689851717223234738597532817226994176057278249) (121693499389766885852575848524675312181854116706277952098235337182835244841) := rfl
  have hBridge2 : q11EdgeS002G016082P01LogP2 = N3.frac (537465768562422387096694672024167265502001) (24557166407907973212589619400014459191463167034161) := rfl
  have hBridge3 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt4 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge8 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge10 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge9.trans hBridge8
  have hInt11 : (24557166407907973212589619400014459191463167034161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121693499389766885852575848524675312181854116706277952098235337182835244841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (537465768562422387096694672024167265502001 : Int) * (733120568912387280249 : Int) * (121693499389766885852575848524675312181854116706277952098235337182835244841 : Int) = (394027210019416574689851717223234738597532817226994176057278249 : Int) * 24557166407907973212589619400014459191463167034161 * 4955518782923536978709881 := rfl
  have hBridge15 : (q11EdgeS002G016082P01LogP2 * (q11EdgeS002G016082P01LogY ^ 2)) = N3.frac (394027210019416574689851717223234738597532817226994176057278249) (121693499389766885852575848524675312181854116706277952098235337182835244841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121693499389766885852575848524675312181854116706277952098235337182835244841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121693499389766885852575848524675312181854116706277952098235337182835244841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (394027210019416574689851717223234738597532817226994176057278249 : Int) * 121693499389766885852575848524675312181854116706277952098235337182835244841 = (394027210019416574689851717223234738597532817226994176057278249 : Int) * 121693499389766885852575848524675312181854116706277952098235337182835244841 := rfl
  have hBridge19 : (q11EdgeS002G016082P01LogP2 * (q11EdgeS002G016082P01LogY ^ 2)) = q11EdgeS002G016082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 2 q11EdgeS002G016082P01LogP2 q11EdgeS002G016082P01LogP3 q11EdgeS002G016082P01LogP2_exact hBridge19
theorem q11EdgeS002G016082P01LogP4_exact : (q11EdgeS002G016082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P01LogP4 := by
  have hBridge1 : q11EdgeS002G016082P01LogP4 = N3.frac (288869452376395384758955525829498613336364155903193587015063860799188207646535004001) (603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921) := rfl
  have hBridge2 : q11EdgeS002G016082P01LogP3 = N3.frac (394027210019416574689851717223234738597532817226994176057278249) (121693499389766885852575848524675312181854116706277952098235337182835244841) := rfl
  have hBridge3 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt4 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge8 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge10 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge9.trans hBridge8
  have hInt11 : (121693499389766885852575848524675312181854116706277952098235337182835244841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394027210019416574689851717223234738597532817226994176057278249 : Int) * (733120568912387280249 : Int) * (603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921 : Int) = (288869452376395384758955525829498613336364155903193587015063860799188207646535004001 : Int) * 121693499389766885852575848524675312181854116706277952098235337182835244841 * 4955518782923536978709881 := rfl
  have hBridge15 : (q11EdgeS002G016082P01LogP3 * (q11EdgeS002G016082P01LogY ^ 2)) = N3.frac (288869452376395384758955525829498613336364155903193587015063860799188207646535004001) (603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288869452376395384758955525829498613336364155903193587015063860799188207646535004001 : Int) * 603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921 = (288869452376395384758955525829498613336364155903193587015063860799188207646535004001 : Int) * 603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921 := rfl
  have hBridge19 : (q11EdgeS002G016082P01LogP3 * (q11EdgeS002G016082P01LogY ^ 2)) = q11EdgeS002G016082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 3 q11EdgeS002G016082P01LogP3 q11EdgeS002G016082P01LogP4 q11EdgeS002G016082P01LogP3_exact hBridge19
theorem q11EdgeS002G016082P01LogP5_exact : (q11EdgeS002G016082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P01LogP5 := by
  have hBridge1 : q11EdgeS002G016082P01LogP5 = N3.frac (211776137267592748267781433129360033221893574547872007541206457175386430876350541686790529997248723276249) (2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401) := rfl
  have hBridge2 : q11EdgeS002G016082P01LogP4 = N3.frac (288869452376395384758955525829498613336364155903193587015063860799188207646535004001) (603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921) := rfl
  have hBridge3 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt4 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge8 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge10 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge9.trans hBridge8
  have hInt11 : (603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (288869452376395384758955525829498613336364155903193587015063860799188207646535004001 : Int) * (733120568912387280249 : Int) * (2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401 : Int) = (211776137267592748267781433129360033221893574547872007541206457175386430876350541686790529997248723276249 : Int) * 603054421985683788199147757368681459327068267092161541602043558196045345169238198549035496940973921 * 4955518782923536978709881 := rfl
  have hBridge15 : (q11EdgeS002G016082P01LogP4 * (q11EdgeS002G016082P01LogY ^ 2)) = N3.frac (211776137267592748267781433129360033221893574547872007541206457175386430876350541686790529997248723276249) (2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211776137267592748267781433129360033221893574547872007541206457175386430876350541686790529997248723276249 : Int) * 2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401 = (211776137267592748267781433129360033221893574547872007541206457175386430876350541686790529997248723276249 : Int) * 2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401 := rfl
  have hBridge19 : (q11EdgeS002G016082P01LogP4 * (q11EdgeS002G016082P01LogY ^ 2)) = q11EdgeS002G016082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 4 q11EdgeS002G016082P01LogP4 q11EdgeS002G016082P01LogP5 q11EdgeS002G016082P01LogP4_exact hBridge19
theorem q11EdgeS002G016082P01LogP6_exact : (q11EdgeS002G016082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P01LogP6 := by
  have hBridge1 : q11EdgeS002G016082P01LogP6 = N3.frac (155257442235685417505974778275046852758209753109330032563371232100767953082010563341380259792952730919517499872236445808506001) (14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281) := rfl
  have hBridge2 : q11EdgeS002G016082P01LogP5 = N3.frac (211776137267592748267781433129360033221893574547872007541206457175386430876350541686790529997248723276249) (2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401) := rfl
  have hBridge3 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hInt4 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge8 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge10 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge9.trans hBridge8
  have hInt11 : (2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211776137267592748267781433129360033221893574547872007541206457175386430876350541686790529997248723276249 : Int) * (733120568912387280249 : Int) * (14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281 : Int) = (155257442235685417505974778275046852758209753109330032563371232100767953082010563341380259792952730919517499872236445808506001 : Int) * 2988447515275152806412078709184332045536804394511586548405551488353236059784575994305922563199924020171467388981106246013401 * 4955518782923536978709881 := rfl
  have hBridge15 : (q11EdgeS002G016082P01LogP5 * (q11EdgeS002G016082P01LogY ^ 2)) = N3.frac (155257442235685417505974778275046852758209753109330032563371232100767953082010563341380259792952730919517499872236445808506001) (14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155257442235685417505974778275046852758209753109330032563371232100767953082010563341380259792952730919517499872236445808506001 : Int) * 14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281 = (155257442235685417505974778275046852758209753109330032563371232100767953082010563341380259792952730919517499872236445808506001 : Int) * 14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281 := rfl
  have hBridge19 : (q11EdgeS002G016082P01LogP5 * (q11EdgeS002G016082P01LogY ^ 2)) = q11EdgeS002G016082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01LogY ^ 2) 5 q11EdgeS002G016082P01LogP5 q11EdgeS002G016082P01LogP6 q11EdgeS002G016082P01LogP5_exact hBridge19
def q11EdgeS002G016082P01LogPositive : QI := ⟨((775497479159 : Rat) / 549755813888), ((96937184895 : Rat) / 68719476736)⟩
theorem q11EdgeS002G016082P01LogPositive_exact : logPos q11EdgeS002G016082P01LogArgument q11EdgeS002G016082P01LogK = q11EdgeS002G016082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082P01LogArgument q11EdgeS002G016082P01LogK q11EdgeS002G016082P01LogDown q11EdgeS002G016082P01LogUp q11EdgeS002G016082P01LogY q11EdgeS002G016082P01LogH0 q11EdgeS002G016082P01LogP6 q11EdgeS002G016082P01LogPositive
    q11EdgeS002G016082P01LogDown_exact q11EdgeS002G016082P01LogUp_exact q11EdgeS002G016082P01LogY_exact q11EdgeS002G016082P01LogH0_exact q11EdgeS002G016082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P01LogDown = N3.frac (1126587827083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P01LogUp = N3.frac (281646956771) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G016082P01LogY = N3.frac (27076199307) (2226099454859) := rfl
  have hBridge7 : q11EdgeS002G016082P01LogH0 = N3.frac (164372719439026839002199288954373628950555983469046493407041087245068317117199025090473776937265154840395761473776757416289396) (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055) := rfl
  have hBridge8 : q11EdgeS002G016082P01LogP6 = N3.frac (155257442235685417505974778275046852758209753109330032563371232100767953082010563341380259792952730919517499872236445808506001) (14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1126587827083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1126587827082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2226099454859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226099454858 rfl
  have hInt15 : (0 : Int) * 2226099454859 ≤ (27076199307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27076199307 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G016082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27076199307 : Int) * (164372719439026839002199288954373628950555983469046493407041087245068317117199025090473776937265154840395761473776757416289396 : Int) * (365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 : Int) = (4450588512164683926945748959062304006810119056869300120738505955385445307096360480935761691410451367964771412422011537827642054486648572 : Int) * 2226099454859 * 164364613340133404352664329005138262504524241698137260162305331859427983288151679686825740975995821109430706393960843530737055 := rfl
  have hBridge21 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0) = N3.frac (4450588512164683926945748959062304006810119056869300120738505955385445307096360480935761691410451367964771412422011537827642054486648572) (365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4450588512164683926945748959062304006810119056869300120738505955385445307096360480935761691410451367964771412422011537827642054486648572 : Int) * (365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 : Int) = (8901177024329367853891497918124608013620238113738600241477011910770890614192720961871523382820902735929542824844023075655284108973297144 : Int) * 1 * 365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) = N3.frac (8901177024329367853891497918124608013620238113738600241477011910770890614192720961871523382820902735929542824844023075655284108973297144) (365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32966992006455245290657738942110368891325422055685879636040461245229202945535767138781894668837893242603090284478833091391826502796793463062028990840059458600379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27076199307 : Int) * (155257442235685417505974778275046852758209753109330032563371232100767953082010563341380259792952730919517499872236445808506001 : Int) * (32966992006455245290657738942110368891325422055685879636040461245229202945535767138781894668837893242603090284478833091391826502796793463062028990840059458600379 : Int) = (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307 : Int) * 2226099454859 * 14809307793727193419385331646938344294928965157700406392344325220882708855287972336967082527923377025866207961102065142865424082295019590068417115281 := rfl
  have hBridge31 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) = N3.frac (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307) (32966992006455245290657738942110368891325422055685879636040461245229202945535767138781894668837893242603090284478833091391826502796793463062028990840059458600379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2226099454859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (27076199307 : Int) * (27076199307 : Int) * (4955518782923536978709881 : Int) = (733120568912387280249 : Int) * 2226099454859 * 2226099454859 := rfl
  have hBridge36 : (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) = N3.frac (733120568912387280249) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G016082P01LogY ^ 2) = (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogY) := pow_two q11EdgeS002G016082P01LogY
  have hBridge38 : (q11EdgeS002G016082P01LogY ^ 2) = N3.frac (733120568912387280249) (4955518782923536978709881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4955518782923536978709881 - (733120568912387280249 : Int) * 1) * (4955518782923536978709881 : Int) = (4954785662354624591429632 : Int) * 1 * 4955518782923536978709881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2)) = N3.frac (4954785662354624591429632) (4955518782923536978709881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32966992006455245290657738942110368891325422055685879636040461245229202945535767138781894668837893242603090284478833091391826502796793463062028990840059458600379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4955518782923536978709881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32962114862205810303811598663800223693052201464438023174516364416051424380024710744074762211543397798106744823440601330127195078685743472166556949359101464281088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4954785662354624591429632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307 : Int) * 4955518782923536978709881 * (32962114862205810303811598663800223693052201464438023174516364416051424380024710744074762211543397798106744823440601330127195078685743472166556949359101464281088 : Int) = (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307 : Int) * 32966992006455245290657738942110368891325422055685879636040461245229202945535767138781894668837893242603090284478833091391826502796793463062028990840059458600379 * (4954785662354624591429632 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))) = N3.frac (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307) (32962114862205810303811598663800223693052201464438023174516364416051424380024710744074762211543397798106744823440601330127195078685743472166556949359101464281088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32962114862205810303811598663800223693052201464438023174516364416051424380024710744074762211543397798106744823440601330127195078685743472166556949359101464281088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16481057431102905151905799331900111846526100732219011587258182208025712190012355372037381105771698899053372411720300665063597539342871736083278474679550732140544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307 : Int) * (16481057431102905151905799331900111846526100732219011587258182208025712190012355372037381105771698899053372411720300665063597539342871736083278474679550732140544 : Int) = (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307 : Int) * 1 * 32962114862205810303811598663800223693052201464438023174516364416051424380024710744074762211543397798106744823440601330127195078685743472166556949359101464281088 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2)))) = N3.frac (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307) (16481057431102905151905799331900111846526100732219011587258182208025712190012355372037381105771698899053372411720300665063597539342871736083278474679550732140544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G016082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G016082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G016082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G016082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((281646956771 : Int) * 1099511627776 - (1126587827083 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G016082P01LogUp - q11EdgeS002G016082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1126587827083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1126587827083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1126587827083 : Int) = (1 : Int) * 1099511627776 * (1126587827083 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G016082P01LogUp - q11EdgeS002G016082P01LogDown) / q11EdgeS002G016082P01LogDown) = N3.frac (1) (1126587827083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16481057431102905151905799331900111846526100732219011587258182208025712190012355372037381105771698899053372411720300665063597539342871736083278474679550732140544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8901177024329367853891497918124608013620238113738600241477011910770890614192720961871523382820902735929542824844023075655284108973297144 : Int) * 16481057431102905151905799331900111846526100732219011587258182208025712190012355372037381105771698899053372411720300665063597539342871736083278474679550732140544 - (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307 : Int) * 365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245) * (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 : Int) = (22051712149113776636740235992129333681133861587803732359843692085111867061378226378152661762750906946314316131081319449018757937453616541907727917231297866513619 : Int) * 365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 * 16481057431102905151905799331900111846526100732219011587258182208025712190012355372037381105771698899053372411720300665063597539342871736083278474679550732140544 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))))) = N3.frac (22051712149113776636740235992129333681133861587803732359843692085111867061378226378152661762750906946314316131081319449018757937453616541907727917231297866513619) (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G016082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22051712149113776636740235992129333681133861587803732359843692085111867061378226378152661762750906946314316131081319449018757937453616541907727917231297866513619 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920) * (86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 : Int) = (121943430534441022347064649191528609993717060983551939108649027994853441849365741962592383107345716771867177893670366616545689109852500236980852419519167268590388193956340565603 : Int) * 906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))))) + ((q11EdgeS002G016082P01LogK : Rat) * L2.lo)) = N3.frac (121943430534441022347064649191528609993717060983551939108649027994853441849365741962592383107345716771867177893670366616545689109852500236980852419519167268590388193956340565603) (86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16481057431102905151905799331900111846526100732219011587258182208025712190012355372037381105771698899053372411720300665063597539342871736083278474679550732140544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8901177024329367853891497918124608013620238113738600241477011910770890614192720961871523382820902735929542824844023075655284108973297144 : Int) * 16481057431102905151905799331900111846526100732219011587258182208025712190012355372037381105771698899053372411720300665063597539342871736083278474679550732140544 + (4203781449868458032145279959890302250044369955699482922926639588190549405406942929310559794629426696406797202815021042540413238981541307 : Int) * 365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245) * (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 : Int) = (22051712149113776636740698408088819211517397568599320293091196965806994004499748308507362723185501710036540292658728685955362685145926194222407362687585836057389 : Int) * 365891976154581290575801880582553307971243854465373711283063757112981718417324216464547965830793035976365780087431519473565554945971100245 * 16481057431102905151905799331900111846526100732219011587258182208025712190012355372037381105771698899053372411720300665063597539342871736083278474679550732140544 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))))) = N3.frac (22051712149113776636740698408088819211517397568599320293091196965806994004499748308507362723185501710036540292658728685955362685145926194222407362687585836057389) (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1126587827083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((22051712149113776636740698408088819211517397568599320293091196965806994004499748308507362723185501710036540292658728685955362685145926194222407362687585836057389 : Int) * 1126587827083 + (1 : Int) * 906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920) * (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 : Int) = (22051712149918381601324500511690248759589007878186831826336515956848993382667117963623286378632059537449830051001406422612794440296544406064986267014453080867629 : Int) * 906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 * 1126587827083 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))))) + ((q11EdgeS002G016082P01LogUp - q11EdgeS002G016082P01LogDown) / q11EdgeS002G016082P01LogDown)) = N3.frac (22051712149918381601324500511690248759589007878186831826336515956848993382667117963623286378632059537449830051001406422612794440296544406064986267014453080867629) (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G016082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((22051712149918381601324500511690248759589007878186831826336515956848993382667117963623286378632059537449830051001406422612794440296544406064986267014453080867629 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920) * (86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 : Int) = (121943430534517755456195239710192229478157367095544976501228172944984020614842664153101554875227349737151489745320125322875979662767325765823230471192185829507591203772963355037 : Int) * 906458158710659783354818963254506151558935540272045637299200021441414170450679545462055960817443439447935482644616536578497864663857945484580316107375290267729920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))))) + ((q11EdgeS002G016082P01LogUp - q11EdgeS002G016082P01LogDown) / q11EdgeS002G016082P01LogDown)) + ((q11EdgeS002G016082P01LogK : Rat) * L2.hi)) = N3.frac (121943430534517755456195239710192229478157367095544976501228172944984020614842664153101554875227349737151489745320125322875979662767325765823230471192185829507591203772963355037) (86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1550994958318 : Int) * 86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 ≤ (121943430534441022347064649191528609993717060983551939108649027994853441849365741962592383107345716771867177893670366616545689109852500236980852419519167268590388193956340565603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41188636682842999513892855723480597799277302159775176961178553438969164083197592923447781103170539295240576211048985836441869485345836922655783367348207868668820762375044988928 rfl
  have hInt114 : (121943430534441022347064649191528609993717060983551939108649027994853441849365741962592383107345716771867177893670366616545689109852500236980852419519167268590388193956340565603 : Int) * 1099511627776 < ((1550994958318 : Int)+1) * 86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45257949803082654263689213983865951383513028753009937069583167355843436095585780476482787669855301411387792418846847806374470452232168437430687819039358723331179237624955011071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))))) + ((q11EdgeS002G016082P01LogK : Rat) * L2.lo))) = N3.frac (1550994958318) 1099511627776 := root129_rdn_cert (1550994958318 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1550994958320 : Int)-1) * 86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 < (121943430534517755456195239710192229478157367095544976501228172944984020614842664153101554875227349737151489745320125322875979662767325765823230471192185829507591203772963355037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39110995921406375068259153544964926117673270340120469958739834826667834553649248284635109282880121232047033815998873524040408248290960088345390194495538161190251235930078707711 rfl
  have hInt118 : (121943430534517755456195239710192229478157367095544976501228172944984020614842664153101554875227349737151489745320125322875979662767325765823230471192185829507591203772963355037 : Int) * 1099511627776 ≤ (1550994958320 : Int) * 86446586485925653777582069707346549182790330912785114030761720794812600178783373399930568773025840706628368629895833642816339937578005360086471186387566592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47335590564519278709322916162381623065117060572664644072021885968144765625134125115295459490145719474581334813896960118775931689287045271741080991892028430809748764069921292288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))))) + ((q11EdgeS002G016082P01LogUp - q11EdgeS002G016082P01LogDown) / q11EdgeS002G016082P01LogDown)) + ((q11EdgeS002G016082P01LogK : Rat) * L2.hi))) = N3.frac (1550994958320) 1099511627776 := root129_rup_cert (1550994958320 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G016082P01LogPositive.lo = N3.frac (775497479159) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G016082P01LogPositive.hi = N3.frac (96937184895) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1550994958318 : Int) * 549755813888 = (775497479159 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))))) + ((q11EdgeS002G016082P01LogK : Rat) * L2.lo))) = q11EdgeS002G016082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1550994958320 : Int) * 68719476736 = (96937184895 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P01LogY * q11EdgeS002G016082P01LogP6) / ((1 : Rat) - (q11EdgeS002G016082P01LogY ^ 2))))) + ((q11EdgeS002G016082P01LogUp - q11EdgeS002G016082P01LogDown) / q11EdgeS002G016082P01LogDown)) + ((q11EdgeS002G016082P01LogK : Rat) * L2.hi))) = q11EdgeS002G016082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G016082P01LogValue : QI := ⟨((775497479159 : Rat) / 549755813888), ((96937184895 : Rat) / 68719476736)⟩
theorem q11EdgeS002G016082P01LogValue_exact : logI q11EdgeS002G016082P01LogArgument = q11EdgeS002G016082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082P01LogArgument q11EdgeS002G016082P01LogK q11EdgeS002G016082P01LogPositive q11EdgeS002G016082P01LogValue q11EdgeS002G016082P01LogK_exact q11EdgeS002G016082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P01LogArgument = N3.frac (6322777598616572105185695140646910991489) (1542704288647764929650666900938006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1542704288647764929650666900938006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1542704288647764929650666900938006249999 rfl
  have hInt7 : (0 : Int) * 1542704288647764929650666900938006250000 < (6322777598616572105185695140646910991489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6322777598616572105185695140646910991488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P01LogPositive.lo = N3.frac (775497479159) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G016082P01LogPositive.hi = N3.frac (96937184895) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G016082P01LogValue.lo = N3.frac (775497479159) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G016082P01LogValue.hi = N3.frac (96937184895) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (775497479159 : Int) * 549755813888 = (775497479159 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G016082P01LogPositive.lo = q11EdgeS002G016082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96937184895 : Int) * 68719476736 = (96937184895 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G016082P01LogPositive.hi = q11EdgeS002G016082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082P01AtanMagnitude : Rat := ((79238762956004213183 : Rat) / 6632951365625000000)
def q11EdgeS002G016082P01AtanReduced : Rat := ((6632951365625000000 : Rat) / 79238762956004213183)
def q11EdgeS002G016082P01AtanRatio : Rat := ((6632951365625000000 : Rat) / 79238762956004213183)
def q11EdgeS002G016082P01AtanDown : Rat := ((92038377189 : Rat) / 1099511627776)
def q11EdgeS002G016082P01AtanUp : Rat := ((46019188595 : Rat) / 549755813888)
def q11EdgeS002G016082P01AtanIndex : Nat := 0
theorem q11EdgeS002G016082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082P01AtanArgument = q11EdgeS002G016082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082P01AtanArgument = N3.frac (79238762956004213183) (6632951365625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6632951365625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6632951365624999999 rfl
  have hInt5 : (0 : Int) * 6632951365625000000 ≤ (79238762956004213183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79238762956004213183 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082P01AtanMagnitude = N3.frac (79238762956004213183) (6632951365625000000) := rfl
  have hInt8 : (6632951365625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6632951365625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79238762956004213183 : Int) * 6632951365625000000 = (79238762956004213183 : Int) * 6632951365625000000 := rfl
  have hBridge11 : q11EdgeS002G016082P01AtanArgument = q11EdgeS002G016082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082P01AtanMagnitude = q11EdgeS002G016082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G016082P01AtanMagnitude = N3.frac (79238762956004213183) (6632951365625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6632951365625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6632951365624999999 rfl
  have hInt5 : (1 : Int) * 6632951365625000000 < (79238762956004213183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72605811590379213182 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6632951365625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6632951365625000000 * (79238762956004213183 : Int) = (6632951365625000000 : Int) * 1 * (79238762956004213183 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082P01AtanMagnitude) = N3.frac (6632951365625000000) (79238762956004213183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082P01AtanReduced = N3.frac (6632951365625000000) (79238762956004213183) := rfl
  have hInt14 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6632951365625000000 : Int) * 79238762956004213183 = (6632951365625000000 : Int) * 79238762956004213183 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082P01AtanMagnitude) = q11EdgeS002G016082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082P01AtanIndex_exact : atIdx q11EdgeS002G016082P01AtanReduced = q11EdgeS002G016082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G016082P01AtanReduced = N3.frac (6632951365625000000) (79238762956004213183) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79238762956004213183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79238762956004213182 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6632951365625000000 : Int) * 8 < (1 : Int) * 79238762956004213183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26175152031004213182 rfl
  have hBridge13 : q11EdgeS002G016082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082P01AtanIndex]
theorem q11EdgeS002G016082P01AtanRatio_exact : (q11EdgeS002G016082P01AtanReduced - (q11EdgeS002G016082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082P01AtanReduced * ((q11EdgeS002G016082P01AtanIndex : Rat) / 4)) = q11EdgeS002G016082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G016082P01AtanReduced = N3.frac (6632951365625000000) (79238762956004213183) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6632951365625000000 : Int) * 1 - (0 : Int) * 79238762956004213183) * (79238762956004213183 : Int) = (6632951365625000000 : Int) * 79238762956004213183 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082P01AtanReduced - ((q11EdgeS002G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6632951365625000000) (79238762956004213183) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6632951365625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79238762956004213183 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082P01AtanReduced * ((q11EdgeS002G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082P01AtanReduced * ((q11EdgeS002G016082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6632951365625000000 : Int) * 1 * (79238762956004213183 : Int) = (6632951365625000000 : Int) * 79238762956004213183 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P01AtanReduced - ((q11EdgeS002G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P01AtanReduced * ((q11EdgeS002G016082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6632951365625000000) (79238762956004213183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082P01AtanRatio = N3.frac (6632951365625000000) (79238762956004213183) := rfl
  have hInt35 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79238762956004213183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6632951365625000000 : Int) * 79238762956004213183 = (6632951365625000000 : Int) * 79238762956004213183 := rfl
  have hBridge38 : ((q11EdgeS002G016082P01AtanReduced - ((q11EdgeS002G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P01AtanReduced * ((q11EdgeS002G016082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082P01AtanDown_exact : rdn q11EdgeS002G016082P01AtanRatio = q11EdgeS002G016082P01AtanDown := by
  have hBridge1 : q11EdgeS002G016082P01AtanRatio = N3.frac (6632951365625000000) (79238762956004213183) := rfl
  have hInt2 : 0 < (79238762956004213183 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92038377189 : Int) * 79238762956004213183 ≤ (6632951365625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42909496389879717413 rfl
  have hInt4 : (6632951365625000000 : Int) * 1099511627776 < ((92038377189 : Int)+1) * 79238762956004213183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36329266566124495769 rfl
  have hBridge5 : (rdn q11EdgeS002G016082P01AtanRatio) = N3.frac (92038377189) 1099511627776 := root129_rdn_cert (92038377189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92038377189 : Int) * 1099511627776 = (92038377189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082P01AtanRatio) = q11EdgeS002G016082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082P01AtanUp_exact : rup q11EdgeS002G016082P01AtanRatio = q11EdgeS002G016082P01AtanUp := by
  have hBridge1 : q11EdgeS002G016082P01AtanRatio = N3.frac (6632951365625000000) (79238762956004213183) := rfl
  have hInt2 : 0 < (79238762956004213183 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92038377190 : Int)-1) * 79238762956004213183 < (6632951365625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42909496389879717412 rfl
  have hInt4 : (6632951365625000000 : Int) * 1099511627776 ≤ (92038377190 : Int) * 79238762956004213183 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36329266566124495770 rfl
  have hBridge5 : (rup q11EdgeS002G016082P01AtanRatio) = N3.frac (92038377190) 1099511627776 := root129_rup_cert (92038377190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P01AtanUp = N3.frac (46019188595) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92038377190 : Int) * 549755813888 = (46019188595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082P01AtanRatio) = q11EdgeS002G016082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082P01AtanH0 : Rat := ((90168531218524593917616736516921107149941049786227510505686478919678868469547640261242476720596999286871841138661185508927 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G016082P01AtanH1 : Rat := ((74446802345106653974974287711534022125019356792456181469887517168451206009575450536290349324785019 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G016082P01AtanH2 : Rat := ((12306362523747045067604711297446864234396226668663407229542888207501513007 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G016082P01AtanH3 : Rat := ((1453582168043963679991440647843996871223391502885 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G016082P01AtanH4 : Rat := ((1201994949989150836535677 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G016082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P01AtanP1 : Rat := ((8471062875584635541721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G016082P01AtanP2 : Rat := ((71758906242108234491098352132393407131641841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G016082P01AtanP3 : Rat := ((607874206660081633953499164775213057898823672182449207473184748361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G016082P01AtanP4 : Rat := ((5149340625063680139961766183243301866103828442893787423594312590616736684814148301869281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G016082P01AtanP5 : Rat := ((43620388202716722890344978823051197803138748357200962161494937770776989322729534707924692608711454334363772601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G016082P01AtanP6 : Rat := ((369511051122623634705039654901512873509237019712408256740457605175012230186862944406100246275776326574053216613821805535462892186321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G016082P01AtanH6_exact : hsum (-q11EdgeS002G016082P01AtanDown ^ 2) 6 0 = q11EdgeS002G016082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge8 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (-8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082P01AtanH5_exact : hsum (-q11EdgeS002G016082P01AtanDown ^ 2) 5 1 = q11EdgeS002G016082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge8 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (-8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8471062875584635541721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH6)) = q11EdgeS002G016082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P01AtanDown ^ 2) 5 0 q11EdgeS002G016082P01AtanH6 q11EdgeS002G016082P01AtanH5 q11EdgeS002G016082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f846a69776433987 : q11EdgeS002G016082P01AtanH4 = N3.frac (1201994949989150836535677) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanH4_exact : hsum (-q11EdgeS002G016082P01AtanDown ^ 2) 4 2 = q11EdgeS002G016082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge8 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (-8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P01AtanH4 = N3.frac (1201994949989150836535677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f846a69776433987
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8471062875584635541721 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-770096625053148685611 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH5) = N3.frac (-770096625053148685611) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-770096625053148685611 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1201994949989150836535677 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH5)) = N3.frac (1201994949989150836535677) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1201994949989150836535677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1201994949989150836535677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH5)) = q11EdgeS002G016082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P01AtanDown ^ 2) 4 1 q11EdgeS002G016082P01AtanH5 q11EdgeS002G016082P01AtanH4 q11EdgeS002G016082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4995fd1cee5b7004 : q11EdgeS002G016082P01AtanH3 = N3.frac (1453582168043963679991440647843996871223391502885) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanH3_exact : hsum (-q11EdgeS002G016082P01AtanDown ^ 2) 3 3 = q11EdgeS002G016082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge8 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (-8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P01AtanH3 = N3.frac (1453582168043963679991440647843996871223391502885) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4995fd1cee5b7004
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P01AtanH4 = N3.frac (1201994949989150836535677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f846a69776433987
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8471062875584635541721 : Int) * (1201994949989150836535677 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1131352755277034030320597838898021204648720013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH4) = N3.frac (-1131352755277034030320597838898021204648720013) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1131352755277034030320597838898021204648720013 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1453582168043963679991440647843996871223391502885 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH4)) = N3.frac (1453582168043963679991440647843996871223391502885) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1453582168043963679991440647843996871223391502885 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1453582168043963679991440647843996871223391502885 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH4)) = q11EdgeS002G016082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P01AtanDown ^ 2) 3 2 q11EdgeS002G016082P01AtanH4 q11EdgeS002G016082P01AtanH3 q11EdgeS002G016082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5fc7fdae3eae334b : q11EdgeS002G016082P01AtanH2 = N3.frac (12306362523747045067604711297446864234396226668663407229542888207501513007) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanH2_exact : hsum (-q11EdgeS002G016082P01AtanDown ^ 2) 2 4 = q11EdgeS002G016082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge8 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (-8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P01AtanH2 = N3.frac (12306362523747045067604711297446864234396226668663407229542888207501513007) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fc7fdae3eae334b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P01AtanH3 = N3.frac (1453582168043963679991440647843996871223391502885) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4995fd1cee5b7004
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8471062875584635541721 : Int) * (1453582168043963679991440647843996871223391502885 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-12313385940329047895674241550713075279232121893185095461671040309365085 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH3) = N3.frac (-12313385940329047895674241550713075279232121893185095461671040309365085) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-12313385940329047895674241550713075279232121893185095461671040309365085 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12306362523747045067604711297446864234396226668663407229542888207501513007 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH3)) = N3.frac (12306362523747045067604711297446864234396226668663407229542888207501513007) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12306362523747045067604711297446864234396226668663407229542888207501513007 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12306362523747045067604711297446864234396226668663407229542888207501513007 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH3)) = q11EdgeS002G016082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P01AtanDown ^ 2) 2 3 q11EdgeS002G016082P01AtanH3 q11EdgeS002G016082P01AtanH2 q11EdgeS002G016082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b03546f8f4afe5bc : q11EdgeS002G016082P01AtanH1 = N3.frac (74446802345106653974974287711534022125019356792456181469887517168451206009575450536290349324785019) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanH1_exact : hsum (-q11EdgeS002G016082P01AtanDown ^ 2) 1 5 = q11EdgeS002G016082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge8 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (-8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P01AtanH1 = N3.frac (74446802345106653974974287711534022125019356792456181469887517168451206009575450536290349324785019) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b03546f8f4afe5bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P01AtanH2 = N3.frac (12306362523747045067604711297446864234396226668663407229542888207501513007) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fc7fdae3eae334b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-8471062875584635541721 : Int) * (12306362523747045067604711297446864234396226668663407229542888207501513007 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-104247970708399636283824001466767295358433830008888492752979701775494797582322904837774572665047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH2) = N3.frac (-104247970708399636283824001466767295358433830008888492752979701775494797582322904837774572665047) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-104247970708399636283824001466767295358433830008888492752979701775494797582322904837774572665047 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74446802345106653974974287711534022125019356792456181469887517168451206009575450536290349324785019 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH2)) = N3.frac (74446802345106653974974287711534022125019356792456181469887517168451206009575450536290349324785019) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74446802345106653974974287711534022125019356792456181469887517168451206009575450536290349324785019 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74446802345106653974974287711534022125019356792456181469887517168451206009575450536290349324785019 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH2)) = q11EdgeS002G016082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P01AtanDown ^ 2) 1 4 q11EdgeS002G016082P01AtanH2 q11EdgeS002G016082P01AtanH1 q11EdgeS002G016082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c82bff5824e09871 : q11EdgeS002G016082P01AtanH0 = N3.frac (90168531218524593917616736516921107149941049786227510505686478919678868469547640261242476720596999286871841138661185508927) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanH0_exact : hsum (-q11EdgeS002G016082P01AtanDown ^ 2) 0 6 = q11EdgeS002G016082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge8 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (-8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P01AtanH0 = N3.frac (90168531218524593917616736516921107149941049786227510505686478919678868469547640261242476720596999286871841138661185508927) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c82bff5824e09871
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P01AtanH1 = N3.frac (74446802345106653974974287711534022125019356792456181469887517168451206009575450536290349324785019) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b03546f8f4afe5bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-8471062875584635541721 : Int) * (74446802345106653974974287711534022125019356792456181469887517168451206009575450536290349324785019 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-210214514517206720340434503184308451598652962795312443386598559243798301041801550795110644207824813384769880384976759233 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH1) = N3.frac (-210214514517206720340434503184308451598652962795312443386598559243798301041801550795110644207824813384769880384976759233) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-210214514517206720340434503184308451598652962795312443386598559243798301041801550795110644207824813384769880384976759233 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90168531218524593917616736516921107149941049786227510505686478919678868469547640261242476720596999286871841138661185508927 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH1)) = N3.frac (90168531218524593917616736516921107149941049786227510505686478919678868469547640261242476720596999286871841138661185508927) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90168531218524593917616736516921107149941049786227510505686478919678868469547640261242476720596999286871841138661185508927 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90168531218524593917616736516921107149941049786227510505686478919678868469547640261242476720596999286871841138661185508927 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P01AtanDown ^ 2)) * q11EdgeS002G016082P01AtanH1)) = q11EdgeS002G016082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P01AtanDown ^ 2) 0 5 q11EdgeS002G016082P01AtanH1 q11EdgeS002G016082P01AtanH0 q11EdgeS002G016082P01AtanH1_exact hBridge33
theorem q11EdgeS002G016082P01AtanP0_exact : (q11EdgeS002G016082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf8e4aaa64e79cf3 : q11EdgeS002G016082P01AtanP1 = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanP1_exact : (q11EdgeS002G016082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G016082P01AtanP1 = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf8e4aaa64e79cf3
  have hBridge2 : q11EdgeS002G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge10 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8471062875584635541721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P01AtanP0 * (q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8471062875584635541721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8471062875584635541721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P01AtanP0 * (q11EdgeS002G016082P01AtanDown ^ 2)) = q11EdgeS002G016082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01AtanDown ^ 2) 0 q11EdgeS002G016082P01AtanP0 q11EdgeS002G016082P01AtanP1 q11EdgeS002G016082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f399b8e8e33ee7e6 : q11EdgeS002G016082P01AtanP2 = N3.frac (71758906242108234491098352132393407131641841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanP2_exact : (q11EdgeS002G016082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G016082P01AtanP2 = N3.frac (71758906242108234491098352132393407131641841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f399b8e8e33ee7e6
  have hBridge2 : q11EdgeS002G016082P01AtanP1 = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf8e4aaa64e79cf3
  have hBridge3 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge10 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8471062875584635541721 : Int) * (8471062875584635541721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (71758906242108234491098352132393407131641841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P01AtanP1 * (q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (71758906242108234491098352132393407131641841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71758906242108234491098352132393407131641841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (71758906242108234491098352132393407131641841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P01AtanP1 * (q11EdgeS002G016082P01AtanDown ^ 2)) = q11EdgeS002G016082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01AtanDown ^ 2) 1 q11EdgeS002G016082P01AtanP1 q11EdgeS002G016082P01AtanP2 q11EdgeS002G016082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eff8f258b9fba2ab : q11EdgeS002G016082P01AtanP3 = N3.frac (607874206660081633953499164775213057898823672182449207473184748361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanP3_exact : (q11EdgeS002G016082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G016082P01AtanP3 = N3.frac (607874206660081633953499164775213057898823672182449207473184748361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eff8f258b9fba2ab
  have hBridge2 : q11EdgeS002G016082P01AtanP2 = N3.frac (71758906242108234491098352132393407131641841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f399b8e8e33ee7e6
  have hBridge3 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge10 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71758906242108234491098352132393407131641841 : Int) * (8471062875584635541721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (607874206660081633953499164775213057898823672182449207473184748361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P01AtanP2 * (q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (607874206660081633953499164775213057898823672182449207473184748361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (607874206660081633953499164775213057898823672182449207473184748361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (607874206660081633953499164775213057898823672182449207473184748361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P01AtanP2 * (q11EdgeS002G016082P01AtanDown ^ 2)) = q11EdgeS002G016082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01AtanDown ^ 2) 2 q11EdgeS002G016082P01AtanP2 q11EdgeS002G016082P01AtanP3 q11EdgeS002G016082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b83da084cf9bb70 : q11EdgeS002G016082P01AtanP4 = N3.frac (5149340625063680139961766183243301866103828442893787423594312590616736684814148301869281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanP4_exact : (q11EdgeS002G016082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G016082P01AtanP4 = N3.frac (5149340625063680139961766183243301866103828442893787423594312590616736684814148301869281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b83da084cf9bb70
  have hBridge2 : q11EdgeS002G016082P01AtanP3 = N3.frac (607874206660081633953499164775213057898823672182449207473184748361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eff8f258b9fba2ab
  have hBridge3 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge10 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (607874206660081633953499164775213057898823672182449207473184748361 : Int) * (8471062875584635541721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5149340625063680139961766183243301866103828442893787423594312590616736684814148301869281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P01AtanP3 * (q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (5149340625063680139961766183243301866103828442893787423594312590616736684814148301869281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5149340625063680139961766183243301866103828442893787423594312590616736684814148301869281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5149340625063680139961766183243301866103828442893787423594312590616736684814148301869281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P01AtanP3 * (q11EdgeS002G016082P01AtanDown ^ 2)) = q11EdgeS002G016082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01AtanDown ^ 2) 3 q11EdgeS002G016082P01AtanP3 q11EdgeS002G016082P01AtanP4 q11EdgeS002G016082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_609a7ae86e8dfb81 : q11EdgeS002G016082P01AtanP5 = N3.frac (43620388202716722890344978823051197803138748357200962161494937770776989322729534707924692608711454334363772601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanP5_exact : (q11EdgeS002G016082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G016082P01AtanP5 = N3.frac (43620388202716722890344978823051197803138748357200962161494937770776989322729534707924692608711454334363772601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_609a7ae86e8dfb81
  have hBridge2 : q11EdgeS002G016082P01AtanP4 = N3.frac (5149340625063680139961766183243301866103828442893787423594312590616736684814148301869281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b83da084cf9bb70
  have hBridge3 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge10 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5149340625063680139961766183243301866103828442893787423594312590616736684814148301869281 : Int) * (8471062875584635541721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43620388202716722890344978823051197803138748357200962161494937770776989322729534707924692608711454334363772601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P01AtanP4 * (q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (43620388202716722890344978823051197803138748357200962161494937770776989322729534707924692608711454334363772601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43620388202716722890344978823051197803138748357200962161494937770776989322729534707924692608711454334363772601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43620388202716722890344978823051197803138748357200962161494937770776989322729534707924692608711454334363772601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P01AtanP4 * (q11EdgeS002G016082P01AtanDown ^ 2)) = q11EdgeS002G016082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01AtanDown ^ 2) 4 q11EdgeS002G016082P01AtanP4 q11EdgeS002G016082P01AtanP5 q11EdgeS002G016082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46359f34d78abea7 : q11EdgeS002G016082P01AtanP6 = N3.frac (369511051122623634705039654901512873509237019712408256740457605175012230186862944406100246275776326574053216613821805535462892186321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanP6_exact : (q11EdgeS002G016082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G016082P01AtanP6 = N3.frac (369511051122623634705039654901512873509237019712408256740457605175012230186862944406100246275776326574053216613821805535462892186321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_46359f34d78abea7
  have hBridge2 : q11EdgeS002G016082P01AtanP5 = N3.frac (43620388202716722890344978823051197803138748357200962161494937770776989322729534707924692608711454334363772601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_609a7ae86e8dfb81
  have hBridge3 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92038377189 : Int) * (92038377189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8471062875584635541721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P01AtanDown ^ 2) = (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanDown) := pow_two q11EdgeS002G016082P01AtanDown
  have hBridge10 : (q11EdgeS002G016082P01AtanDown ^ 2) = N3.frac (8471062875584635541721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43620388202716722890344978823051197803138748357200962161494937770776989322729534707924692608711454334363772601 : Int) * (8471062875584635541721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (369511051122623634705039654901512873509237019712408256740457605175012230186862944406100246275776326574053216613821805535462892186321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P01AtanP5 * (q11EdgeS002G016082P01AtanDown ^ 2)) = N3.frac (369511051122623634705039654901512873509237019712408256740457605175012230186862944406100246275776326574053216613821805535462892186321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (369511051122623634705039654901512873509237019712408256740457605175012230186862944406100246275776326574053216613821805535462892186321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (369511051122623634705039654901512873509237019712408256740457605175012230186862944406100246275776326574053216613821805535462892186321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P01AtanP5 * (q11EdgeS002G016082P01AtanDown ^ 2)) = q11EdgeS002G016082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P01AtanDown ^ 2) 5 q11EdgeS002G016082P01AtanP5 q11EdgeS002G016082P01AtanP6 q11EdgeS002G016082P01AtanP5_exact hBridge19
def q11EdgeS002G016082P01AtanSeries : QI := ⟨((130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Rat) / (455 * 2 ^ 520)), ((130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G016082P01AtanShifted : QI := ⟨((130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Rat) / (455 * 2 ^ 520)), ((130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G016082P01AtanPositive : QI := ⟨((44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493 : Rat) / (8678436279296875 * 2 ^ 520)), ((44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G016082P01AtanValue : QI := ⟨((1635284523687 : Rat) / 1099511627776), ((1635284523689 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_97fd3d208fc582bc : q11EdgeS002G016082P01AtanSeries.lo = N3.frac (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc62e5bf06c24074 : q11EdgeS002G016082P01AtanSeries.hi = N3.frac (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanSeries_exact : atser q11EdgeS002G016082P01AtanRatio = q11EdgeS002G016082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082P01AtanRatio q11EdgeS002G016082P01AtanDown q11EdgeS002G016082P01AtanUp q11EdgeS002G016082P01AtanH0 q11EdgeS002G016082P01AtanP6 q11EdgeS002G016082P01AtanSeries
    q11EdgeS002G016082P01AtanDown_exact q11EdgeS002G016082P01AtanUp_exact q11EdgeS002G016082P01AtanH0_exact q11EdgeS002G016082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P01AtanDown = N3.frac (92038377189) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P01AtanUp = N3.frac (46019188595) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082P01AtanH0 = N3.frac (90168531218524593917616736516921107149941049786227510505686478919678868469547640261242476720596999286871841138661185508927) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c82bff5824e09871
  have hBridge7 : q11EdgeS002G016082P01AtanP6 = N3.frac (369511051122623634705039654901512873509237019712408256740457605175012230186862944406100246275776326574053216613821805535462892186321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_46359f34d78abea7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92038377189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92038377189 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (92038377189 : Int) * (90168531218524593917616736516921107149941049786227510505686478919678868469547640261242476720596999286871841138661185508927 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (8298965286868688359062664387483614940821759119339435429290832276186700930952944874569117570198858385626674530622985442344524152666203 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanH0) = N3.frac (8298965286868688359062664387483614940821759119339435429290832276186700930952944874569117570198858385626674530622985442344524152666203) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92038377189 : Int) * (369511051122623634705039654901512873509237019712408256740457605175012230186862944406100246275776326574053216613821805535462892186321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (34009197498727895982268590517027834498782402895892859437436188741561413999626583629895792059275694059019554091261652688705941786757453064231669 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanP6) = N3.frac (34009197498727895982268590517027834498782402895892859437436188741561413999626583629895792059275694059019554091261652688705941786757453064231669) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34009197498727895982268590517027834498782402895892859437436188741561413999626583629895792059275694059019554091261652688705941786757453064231669 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (34009197498727895982268590517027834498782402895892859437436188741561413999626583629895792059275694059019554091261652688705941786757453064231669 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanP6) / (13 : Rat)) = N3.frac (34009197498727895982268590517027834498782402895892859437436188741561413999626583629895792059275694059019554091261652688705941786757453064231669) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((8298965286868688359062664387483614940821759119339435429290832276186700930952944874569117570198858385626674530622985442344524152666203 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (34009197498727895982268590517027834498782402895892859437436188741561413999626583629895792059275694059019554091261652688705941786757453064231669 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanH0) - ((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanP6) / (13 : Rat))) = N3.frac (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((8298965286868688359062664387483614940821759119339435429290832276186700930952944874569117570198858385626674530622985442344524152666203 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (34009197498727895982268590517027834498782402895892859437436188741561413999626583629895792059275694059019554091261652688705941786757453064231669 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130426834347955297988458190576029780504824839356383909075242869720998713742991232251629952779633832411646886695824688973717093891731560472522621674171145514879 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanH0) + ((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanP6) / (13 : Rat))) = N3.frac (130426834347955297988458190576029780504824839356383909075242869720998713742991232251629952779633832411646886695824688973717093891731560472522621674171145514879) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46019188595 : Int) * 1099511627776 - (92038377189 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G016082P01AtanUp - q11EdgeS002G016082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((130426834347955297988458190576029780504824839356383909075242869720998713742991232251629952779633832411646886695824688973717093891731560472522621674171145514879 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanH0) + ((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P01AtanUp - q11EdgeS002G016082P01AtanDown)) = N3.frac (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082P01AtanSeries.lo = N3.frac (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97fd3d208fc582bc
  have hBridge52 : q11EdgeS002G016082P01AtanSeries.hi = N3.frac (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc62e5bf06c24074
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanH0) - ((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanP6) / (13 : Rat))) = q11EdgeS002G016082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanH0) + ((q11EdgeS002G016082P01AtanDown * q11EdgeS002G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P01AtanUp - q11EdgeS002G016082P01AtanDown)) = q11EdgeS002G016082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1976b2a55ccabc63 : q11EdgeS002G016082P01AtanShifted.lo = N3.frac (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4969772aa66e292e : q11EdgeS002G016082P01AtanShifted.hi = N3.frac (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanShifted_exact : atanS q11EdgeS002G016082P01AtanReduced = q11EdgeS002G016082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082P01AtanReduced q11EdgeS002G016082P01AtanRatio q11EdgeS002G016082P01AtanIndex q11EdgeS002G016082P01AtanSeries q11EdgeS002G016082P01AtanShifted
    q11EdgeS002G016082P01AtanIndex_exact q11EdgeS002G016082P01AtanRatio_exact q11EdgeS002G016082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P01AtanSeries.lo = N3.frac (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97fd3d208fc582bc
  have hBridge5 : q11EdgeS002G016082P01AtanSeries.hi = N3.frac (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc62e5bf06c24074
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082P01AtanSeries.lo) = N3.frac (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082P01AtanSeries.hi) = N3.frac (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082P01AtanShifted.lo = N3.frac (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1976b2a55ccabc63
  have hBridge17 : q11EdgeS002G016082P01AtanShifted.hi = N3.frac (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4969772aa66e292e
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082P01AtanSeries.lo) = q11EdgeS002G016082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082P01AtanSeries.hi) = q11EdgeS002G016082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d705242f0c6c22f2 : q11EdgeS002G016082P01AtanPositive.lo = N3.frac (44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b987d176a52a5c7 : q11EdgeS002G016082P01AtanPositive.hi = N3.frac (44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P01AtanPositive_exact : atanP q11EdgeS002G016082P01AtanMagnitude = q11EdgeS002G016082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082P01AtanMagnitude q11EdgeS002G016082P01AtanReduced q11EdgeS002G016082P01AtanShifted q11EdgeS002G016082P01AtanPositive
    q11EdgeS002G016082P01AtanReduced_exact q11EdgeS002G016082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P01AtanMagnitude = N3.frac (79238762956004213183) (6632951365625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6632951365625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6632951365624999999 rfl
  have hInt7 : (1 : Int) * 6632951365625000000 < (79238762956004213183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72605811590379213182 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082P01AtanShifted.lo = N3.frac (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1976b2a55ccabc63
  have hBridge24 : q11EdgeS002G016082P01AtanShifted.hi = N3.frac (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4969772aa66e292e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (130426834349375693578851967041308407244380730025499521230155431594639630159620776392792946136788571688540775542702410227377333905148989301456697843985507544959 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P01AtanShifted.hi) = N3.frac (44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (130426834347952917344633279623311021703488647407968994307040157220838093209779322952649978918779739706202737397240557604930705576043351056597548652456649298049 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P01AtanShifted.lo) = N3.frac (44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082P01AtanPositive.lo = N3.frac (44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d705242f0c6c22f2
  have hBridge46 : q11EdgeS002G016082P01AtanPositive.hi = N3.frac (44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b987d176a52a5c7
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P01AtanShifted.hi) = q11EdgeS002G016082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P01AtanShifted.lo) = q11EdgeS002G016082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082P01AtanValue_exact : atanI q11EdgeS002G016082P01AtanArgument = q11EdgeS002G016082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082P01AtanArgument q11EdgeS002G016082P01AtanMagnitude q11EdgeS002G016082P01AtanPositive q11EdgeS002G016082P01AtanValue
    q11EdgeS002G016082P01AtanMagnitude_exact q11EdgeS002G016082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P01AtanArgument = N3.frac (79238762956004213183) (6632951365625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6632951365625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6632951365624999999 rfl
  have hInt7 : (0 : Int) * 6632951365625000000 ≤ (79238762956004213183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79238762956004213183 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P01AtanPositive.lo = N3.frac (44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d705242f0c6c22f2
  have hBridge10 : q11EdgeS002G016082P01AtanPositive.hi = N3.frac (44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b987d176a52a5c7
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1635284523687 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20708538132351503135480618563026556950550888463427556861479998142459426601534788759416782864967432197870061746838284689707209857637859207826984897576879382627401502522605568 rfl
  have hInt13 : (44302958039954936215203605186045549991210528508675774780784376641834401345467099341569903255156604149858763649728121796180773078396207727738925541098992740698736832730562493 : Int) * 1099511627776 < ((1635284523687 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9079316399503387881639407678104595334620554155564332722817953307215390945747749690020974975198295632203007078722511956476667176929697868958304703486442217372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G016082P01AtanPositive.lo) = N3.frac (1635284523687) 1099511627776 := root129_rdn_cert (1635284523687 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1635284523689 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20758464015698961800013471474728134800342981485943081219038220311991149546350178118237763598656599070294771630226524126988967970383627468592969107431470935210893466849509375 rfl
  have hInt17 : (44302958039982073518403895765963380536477328335802957010928100263731422579083502074895222976171078365206577250968551811339107865446711415042018029442775850921492321263222851 : Int) * 1099511627776 ≤ (1635284523689 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9029390516155929217106554766403017484828461133048808365259731137683668000932360331199994241509128759778297195334272519194909064183929608192320493631850664789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G016082P01AtanPositive.hi) = N3.frac (1635284523689) 1099511627776 := root129_rup_cert (1635284523689 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082P01AtanValue.lo = N3.frac (1635284523687) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G016082P01AtanValue.hi = N3.frac (1635284523689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635284523687 : Int) * 1099511627776 = (1635284523687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082P01AtanPositive.lo) = q11EdgeS002G016082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635284523689 : Int) * 1099511627776 = (1635284523689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082P01AtanPositive.hi) = q11EdgeS002G016082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082P01 : EV := ⟨⟨((-377513913775 : Rat) / 1099511627776), ((-94378478443 : Rat) / 274877906944)⟩, ⟨((775497479159 : Rat) / 1099511627776), ((96937184895 : Rat) / 137438953472)⟩, ⟨((1635284523687 : Rat) / 1099511627776), ((1635284523689 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G016082P01AtU_exact : edge q11EdgeS002G016082P01U q11EdgeS002G016082Y = q11EdgeS002G016082P01 := by
  refine q11Edge082_exact q11EdgeS002G016082P01U q11EdgeS002G016082Y q11EdgeS002G016082P01LogArgument q11EdgeS002G016082P01AtanArgument q11EdgeS002G016082P01LogValue q11EdgeS002G016082P01AtanValue q11EdgeS002G016082P01
    q11EdgeS002G016082P01LogArgument_exact q11EdgeS002G016082P01AtanArgument_exact q11EdgeS002G016082P01LogValue_exact q11EdgeS002G016082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P01U = N3.frac (79238762956004213183) (39277274455437522500) := rfl
  have hBridge5 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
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
  have hInt17 : 0 < (39277274455437522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39277274455437522499 rfl
  have hInt18 : (0 : Int) * 39277274455437522500 ≤ (79238762956004213183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79238762956004213183 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082P01LogValue.lo = N3.frac (775497479159) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G016082P01LogValue.hi = N3.frac (96937184895) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (775497479159 : Int) * (1099511627776 : Int) = (775497479159 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.lo) = N3.frac (775497479159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (96937184895 : Int) * (137438953472 : Int) = (96937184895 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.hi) = N3.frac (96937184895) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082P01AtanValue.lo = N3.frac (1635284523687) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G016082P01AtanValue.hi = N3.frac (1635284523689) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((775497479159 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-324014148617 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.lo) - (1 : Rat)) = N3.frac (-324014148617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79238762956004213183 : Int) * (-324014148617 : Int) * (43185819971102814338243624960000 : Int) = (-25674480316653983362754712617911 : Int) * 39277274455437522500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.lo) - (1 : Rat))) = N3.frac (-25674480316653983362754712617911) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (1635284523687 : Int) * (1079645499277570358456090624 : Int) = (271169067864377857751484375 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082P01AtanValue.lo) = N3.frac (271169067864377857751484375) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25674480316653983362754712617911 : Int) * 1079645499277570358456090624 + (271169067864377857751484375 : Int) * 43185819971102814338243624960000) * (43185819971102814338243624960000 : Int) = (-14827717602078869052695337617911 : Int) * 43185819971102814338243624960000 * 1079645499277570358456090624 := rfl
  have hBridge57 : ((q11EdgeS002G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P01AtanValue.lo)) = N3.frac (-14827717602078869052695337617911) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((96937184895 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-40501768577 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.hi) - (1 : Rat)) = N3.frac (-40501768577) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79238762956004213183 : Int) * (-40501768577 : Int) * (5398227496387851792280453120000 : Int) = (-3209310039571843074974838550591 : Int) * 39277274455437522500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3209310039571843074974838550591) (5398227496387851792280453120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (1635284523689 : Int) * (1079645499277570358456090624 : Int) = (271169067864709505319765625 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082P01AtanValue.hi) = N3.frac (271169067864709505319765625) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3209310039571843074974838550591 : Int) * 1079645499277570358456090624 + (271169067864709505319765625 : Int) * 5398227496387851792280453120000) * (5398227496387851792280453120000 : Int) = (-1853464700248295548376010425591 : Int) * 5398227496387851792280453120000 * 1079645499277570358456090624 := rfl
  have hBridge77 : ((q11EdgeS002G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P01AtanValue.hi)) = N3.frac (-1853464700248295548376010425591) (5398227496387851792280453120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43185819971102814338243624960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-377513913775 : Int) * 43185819971102814338243624960000 ≤ (-14827717602078869052695337617911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8996090085335733617667881304064 rfl
  have hInt80 : (-14827717602078869052695337617911 : Int) * 1099511627776 < ((-377513913775 : Int)+1) * 43185819971102814338243624960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34189729885767080720575743655935 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P01AtanValue.lo))) = N3.frac (-377513913775) 1099511627776 := root129_rdn_cert (-377513913775 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5398227496387851792280453120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-377513913772 : Int)-1) * 5398227496387851792280453120000 < (-1853464700248295548376010425591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3041800711224709826741884944383 rfl
  have hInt84 : (-1853464700248295548376010425591 : Int) * 1099511627776 ≤ (-377513913772 : Int) * 5398227496387851792280453120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2356426785163141965538568175616 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P01AtanValue.hi))) = N3.frac (-377513913772) 1099511627776 := root129_rup_cert (-377513913772 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082P01.g.lo = N3.frac (-377513913775) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-377513913775 : Int) * 1099511627776 = (-377513913775 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P01AtanValue.lo))) = q11EdgeS002G016082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082P01.g.hi = N3.frac (-94378478443) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-377513913772 : Int) * 274877906944 = (-94378478443 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P01AtanValue.hi))) = q11EdgeS002G016082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082P01.l.lo = N3.frac (775497479159) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775497479159 : Int) * 1099511627776 = (775497479159 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.lo) = q11EdgeS002G016082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082P01.l.hi = N3.frac (96937184895) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (96937184895 : Int) * 137438953472 = (96937184895 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P01LogValue.hi) = q11EdgeS002G016082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082P01.a.lo = N3.frac (1635284523687) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1635284523687 : Int) * 1099511627776 = (1635284523687 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G016082P01AtanValue.lo = q11EdgeS002G016082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082P01.a.hi = N3.frac (1635284523689) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1635284523689 : Int) * 1099511627776 = (1635284523689 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G016082P01AtanValue.hi = q11EdgeS002G016082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082P01_exact : edge (q11EdgeS002G016082X - pinnedEdge 1) q11EdgeS002G016082Y = q11EdgeS002G016082P01 := by
  rw [q11EdgeS002G016082P01U_exact]
  exact q11EdgeS002G016082P01AtU_exact

end Li2Lean.P0.Q11Data
end
