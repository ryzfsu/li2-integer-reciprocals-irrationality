/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G008.Coordinates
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
def q11EdgeS003G008082P07U : Rat := ((3171594171970883 : Rat) / 2525020254100625)
def q11EdgeS003G008082P07LogArgument : Rat := ((10387031378002389875238599799689 : Rat) / 6375727283618384842127625390625)
def q11EdgeS003G008082P07AtanArgument : Rat := ((3171594171970883 : Rat) / 572731862500000)
theorem q11EdgeS003G008082P07U_exact : q11EdgeS003G008082X - pinnedEdge 7 = q11EdgeS003G008082P07U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2525020254100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 32 - (36 : Int) * 20200162032805000) * (2525020254100625 : Int) = (3171594171970883 : Int) * 20200162032805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G008082X - pinnedEdge 7) = N3.frac (3171594171970883) (2525020254100625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082P07U = N3.frac (3171594171970883) (2525020254100625) := rfl
  have hInt9 : (2525020254100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2525020254100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3171594171970883 : Int) * 2525020254100625 = (3171594171970883 : Int) * 2525020254100625 := rfl
  have hBridge12 : (q11EdgeS003G008082X - pinnedEdge 7) = q11EdgeS003G008082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082P07LogArgument_exact : q11EdgeS003G008082P07U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082P07LogArgument := by
  have hBridge1 : q11EdgeS003G008082P07U = N3.frac (3171594171970883) (2525020254100625) := rfl
  have hInt2 : (2525020254100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2525020254100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6375727283618384842127625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3171594171970883 : Int) * (3171594171970883 : Int) * (6375727283618384842127625390625 : Int) = (10059009591679670968988599799689 : Int) * 2525020254100625 * 2525020254100625 := rfl
  have hBridge6 : (q11EdgeS003G008082P07U * q11EdgeS003G008082P07U) = N3.frac (10059009591679670968988599799689) (6375727283618384842127625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07U ^ 2) = (q11EdgeS003G008082P07U * q11EdgeS003G008082P07U) := pow_two q11EdgeS003G008082P07U
  have hBridge8 : (q11EdgeS003G008082P07U ^ 2) = N3.frac (10059009591679670968988599799689) (6375727283618384842127625390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt10 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916370980000 : Int) * (916370980000 : Int) * (16321861846063065195846721 : Int) = (839735772986160400000000 : Int) * 4040032406561 * 4040032406561 := rfl
  have hBridge14 : (q11EdgeS003G008082Y * q11EdgeS003G008082Y) = N3.frac (839735772986160400000000) (16321861846063065195846721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G008082Y ^ 2) = (q11EdgeS003G008082Y * q11EdgeS003G008082Y) := pow_two q11EdgeS003G008082Y
  have hBridge16 : (q11EdgeS003G008082Y ^ 2) = N3.frac (839735772986160400000000) (16321861846063065195846721) := hBridge15.trans hBridge14
  have hInt17 : (6375727283618384842127625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6375727283618384842127625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((10059009591679670968988599799689 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 6375727283618384842127625390625) * (6375727283618384842127625390625 : Int) = (10387031378002389875238599799689 : Int) * 6375727283618384842127625390625 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082P07U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (10387031378002389875238599799689) (6375727283618384842127625390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082P07LogArgument = N3.frac (10387031378002389875238599799689) (6375727283618384842127625390625) := rfl
  have hInt23 : (6375727283618384842127625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6375727283618384842127625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10387031378002389875238599799689 : Int) * 6375727283618384842127625390625 = (10387031378002389875238599799689 : Int) * 6375727283618384842127625390625 := rfl
  have hBridge26 : ((q11EdgeS003G008082P07U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082P07AtanArgument_exact : q11EdgeS003G008082P07U / q11EdgeS003G008082Y = q11EdgeS003G008082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G008082P07U = N3.frac (3171594171970883) (2525020254100625) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (2525020254100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (572731862500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3171594171970883 : Int) * 4040032406561 * (572731862500000 : Int) = (3171594171970883 : Int) * 2525020254100625 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082P07U / q11EdgeS003G008082Y) = N3.frac (3171594171970883) (572731862500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082P07AtanArgument = N3.frac (3171594171970883) (572731862500000) := rfl
  have hInt10 : (572731862500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (572731862500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3171594171970883 : Int) * 572731862500000 = (3171594171970883 : Int) * 572731862500000 := rfl
  have hBridge13 : (q11EdgeS003G008082P07U / q11EdgeS003G008082Y) = q11EdgeS003G008082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082P07LogK : Int := 1
def q11EdgeS003G008082P07LogDown : Rat := ((111954500151 : Rat) / 137438953472)
def q11EdgeS003G008082P07LogUp : Rat := ((895636001209 : Rat) / 1099511627776)
def q11EdgeS003G008082P07LogY : Rat := ((-25484453321 : Rat) / 249393453623)
theorem q11EdgeS003G008082P07LogK_exact : logRed q11EdgeS003G008082P07LogArgument = q11EdgeS003G008082P07LogK := by
  have hBridge1 : q11EdgeS003G008082P07LogArgument = N3.frac (10387031378002389875238599799689) (6375727283618384842127625390625) := rfl
  have hInt2 : (6375727283618384842127625390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1765158175643939663725096269584 : Int) * 10387031378002389875238599799689 + (-2875711670519511874656315743151 : Int) * 6375727283618384842127625390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082P07LogArgument.num = (10387031378002389875238599799689 : Int) ∧ q11EdgeS003G008082P07LogArgument.den = (6375727283618384842127625390625 : Nat) := N3.canonical hInt2 (1765158175643939663725096269584) (-2875711670519511874656315743151) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 103 ≤ 10387031378002389875238599799689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (10387031378002389875238599799689 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 10387031378002389875238599799689 = 103 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 102 ≤ 6375727283618384842127625390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6375727283618384842127625390625 : Nat) < 2 ^ (102 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6375727283618384842127625390625 = 102 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6375727283618384842127625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12751454567236769684255250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10387031378002389875238599799689 : Int) * 1 * (12751454567236769684255250781250 : Int) = (10387031378002389875238599799689 : Int) * 6375727283618384842127625390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082P07LogArgument / pow2z (1 : Int)) = N3.frac (10387031378002389875238599799689) (12751454567236769684255250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12751454567236769684255250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12751454567236769684255250781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (10387031378002389875238599799689 : Int) * 3 ≤ (4 : Int) * 12751454567236769684255250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19844724134939909111305203725933 rfl
  have hBridge42 : (q11EdgeS003G008082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12751454567236769684255250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12751454567236769684255250781249 rfl
  have hInt45 : (2 : Int) * 12751454567236769684255250781250 ≤ (10387031378002389875238599799689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5658184999533630257205297836567 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (103 : Int) - 102 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G008082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10387031378002389875238599799689 : Int) - (Nat.log2 6375727283618384842127625390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G008082P07LogDown_exact : rdn (q11EdgeS003G008082P07LogArgument / pow2z q11EdgeS003G008082P07LogK) = q11EdgeS003G008082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P07LogArgument = N3.frac (10387031378002389875238599799689) (6375727283618384842127625390625) := rfl
  have hInt10 : (6375727283618384842127625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12751454567236769684255250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10387031378002389875238599799689 : Int) * 1 * (12751454567236769684255250781250 : Int) = (10387031378002389875238599799689 : Int) * 6375727283618384842127625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P07LogArgument / pow2z q11EdgeS003G008082P07LogK) = N3.frac (10387031378002389875238599799689) (12751454567236769684255250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12751454567236769684255250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (895636001208 : Int) * 12751454567236769684255250781250 ≤ (10387031378002389875238599799689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2367480792120854847111984811664 rfl
  have hInt18 : (10387031378002389875238599799689 : Int) * 1099511627776 < ((895636001208 : Int)+1) * 12751454567236769684255250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10383973775115914837143265969585 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082P07LogArgument / pow2z q11EdgeS003G008082P07LogK)) = N3.frac (895636001208) 1099511627776 := root129_rdn_cert (895636001208 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P07LogDown = N3.frac (111954500151) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (895636001208 : Int) * 137438953472 = (111954500151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082P07LogArgument / pow2z q11EdgeS003G008082P07LogK)) = q11EdgeS003G008082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P07LogUp_exact : rup (q11EdgeS003G008082P07LogArgument / pow2z q11EdgeS003G008082P07LogK) = q11EdgeS003G008082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P07LogArgument = N3.frac (10387031378002389875238599799689) (6375727283618384842127625390625) := rfl
  have hInt10 : (6375727283618384842127625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12751454567236769684255250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10387031378002389875238599799689 : Int) * 1 * (12751454567236769684255250781250 : Int) = (10387031378002389875238599799689 : Int) * 6375727283618384842127625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P07LogArgument / pow2z q11EdgeS003G008082P07LogK) = N3.frac (10387031378002389875238599799689) (12751454567236769684255250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12751454567236769684255250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((895636001209 : Int)-1) * 12751454567236769684255250781250 < (10387031378002389875238599799689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2367480792120854847111984811663 rfl
  have hInt18 : (10387031378002389875238599799689 : Int) * 1099511627776 ≤ (895636001209 : Int) * 12751454567236769684255250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10383973775115914837143265969586 rfl
  have hBridge19 : (rup (q11EdgeS003G008082P07LogArgument / pow2z q11EdgeS003G008082P07LogK)) = N3.frac (895636001209) 1099511627776 := root129_rup_cert (895636001209 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P07LogUp = N3.frac (895636001209) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (895636001209 : Int) * 1099511627776 = (895636001209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082P07LogArgument / pow2z q11EdgeS003G008082P07LogK)) = q11EdgeS003G008082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P07LogY_exact : logCoordinate q11EdgeS003G008082P07LogDown = q11EdgeS003G008082P07LogY := by
  have hBridge1 : q11EdgeS003G008082P07LogDown = N3.frac (111954500151) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((111954500151 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-25484453321 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082P07LogDown - (1 : Rat)) = N3.frac (-25484453321) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((111954500151 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (249393453623 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082P07LogDown + (1 : Rat)) = N3.frac (249393453623) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25484453321 : Int) * 137438953472 * (249393453623 : Int) = (-25484453321 : Int) * 137438953472 * (249393453623 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082P07LogDown - (1 : Rat)) / (q11EdgeS003G008082P07LogDown + (1 : Rat))) = N3.frac (-25484453321) (249393453623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082P07LogDown = ((q11EdgeS003G008082P07LogDown - (1 : Rat)) / (q11EdgeS003G008082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082P07LogDown = N3.frac (-25484453321) (249393453623) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt23 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25484453321 : Int) * 249393453623 = (-25484453321 : Int) * 249393453623 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082P07LogDown = q11EdgeS003G008082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082P07LogH0 : Rat := ((3236474878691276902225436149184607333165812232207457794014024314232279496776447990168999012546644456476591010164497452 : Rat) / 3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785)
def q11EdgeS003G008082P07LogH1 : Rat := ((17393826988593148543797668607823586149750904391533662632047863639066581238512812631649608033187 : Rat) / 51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665)
def q11EdgeS003G008082P07LogH2 : Rat := ((167995264012201595870914309236277078082025076813312084703321647231795552 : Rat) / 833707167915725479572507840280951108169150542434323550508508591082347385)
def q11EdgeS003G008082P07LogH3 : Rat := ((386116319319358429456335371054277056677621505615 : Rat) / 2680855663123386404943913940311230611195057376213)
def q11EdgeS003G008082P07LogH4 : Rat := ((690013158059714021448788 : Rat) / 6157512376290737730786771)
def q11EdgeS003G008082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P07LogP1 : Rat := ((649457361070227929041 : Rat) / 62197094710007451826129)
def q11EdgeS003G008082P07LogP2 : Rat := ((421794863848304411931858203619387731179681 : Rat) / 3868478590365636947971015786884892656847124641)
def q11EdgeS003G008082P07LogP3 : Rat := ((273937779187895867466118519178165975978789130038993620489015921 : Rat) / 240608129268607642012267774972857462675079521626067402744158323544689)
def q11EdgeS003G008082P07LogP4 : Rat := ((177910907168809656145807767965187275415714018168169537404112375082398774819907261761 : Rat) / 14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881)
def q11EdgeS003G008082P07LogP5 : Rat := ((115545548275465415356044846936214265240555569106376329807328808746130665063046898174153057454152120701201 : Rat) / 930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649)
def q11EdgeS003G008082P07LogP6 : Rat := ((75041906866396394269198586799716561294735411758165988732153375257886841475399661636782958460484588182318862233984610991478241 : Rat) / 57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721)
theorem q11EdgeS003G008082P07LogH6_exact : hsum (q11EdgeS003G008082P07LogY ^ 2) 6 0 = q11EdgeS003G008082P07LogH6 := by
  have hBridge1 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt2 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge6 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge8 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082P07LogH5_exact : hsum (q11EdgeS003G008082P07LogY ^ 2) 5 1 = q11EdgeS003G008082P07LogH5 := by
  have hBridge1 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt2 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge6 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge8 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649457361070227929041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 62197094710007451826129 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH6)) = q11EdgeS003G008082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 5 0 q11EdgeS003G008082P07LogH6 q11EdgeS003G008082P07LogH5 q11EdgeS003G008082P07LogH6_exact hBridge32
theorem q11EdgeS003G008082P07LogH4_exact : hsum (q11EdgeS003G008082P07LogY ^ 2) 4 2 = q11EdgeS003G008082P07LogH4 := by
  have hBridge1 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt2 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge6 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge8 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P07LogH4 = N3.frac (690013158059714021448788) (6157512376290737730786771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (684168041810081970087419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649457361070227929041 : Int) * (1 : Int) * (684168041810081970087419 : Int) = (649457361070227929041 : Int) * 62197094710007451826129 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH5) = N3.frac (649457361070227929041) (684168041810081970087419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (684168041810081970087419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6157512376290737730786771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 684168041810081970087419 + (649457361070227929041 : Int) * 9) * (6157512376290737730786771 : Int) = (690013158059714021448788 : Int) * 9 * 684168041810081970087419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH5)) = N3.frac (690013158059714021448788) (6157512376290737730786771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6157512376290737730786771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6157512376290737730786771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (690013158059714021448788 : Int) * 6157512376290737730786771 = (690013158059714021448788 : Int) * 6157512376290737730786771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH5)) = q11EdgeS003G008082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 4 1 q11EdgeS003G008082P07LogH5 q11EdgeS003G008082P07LogH4 q11EdgeS003G008082P07LogH5_exact hBridge32
theorem q11EdgeS003G008082P07LogH3_exact : hsum (q11EdgeS003G008082P07LogY ^ 2) 3 3 = q11EdgeS003G008082P07LogH3 := by
  have hBridge1 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt2 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge6 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge8 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P07LogH3 = N3.frac (386116319319358429456335371054277056677621505615) (2680855663123386404943913940311230611195057376213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P07LogH4 = N3.frac (690013158059714021448788) (6157512376290737730786771) := rfl
  have hInt19 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6157512376290737730786771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382979380446198057849130562901604373027865339459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649457361070227929041 : Int) * (690013158059714021448788 : Int) * (382979380446198057849130562901604373027865339459 : Int) = (448134124737195943886401164667526235679452308 : Int) * 62197094710007451826129 * 6157512376290737730786771 := rfl
  have hBridge23 : ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH4) = N3.frac (448134124737195943886401164667526235679452308) (382979380446198057849130562901604373027865339459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382979380446198057849130562901604373027865339459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2680855663123386404943913940311230611195057376213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 382979380446198057849130562901604373027865339459 + (448134124737195943886401164667526235679452308 : Int) * 7) * (2680855663123386404943913940311230611195057376213 : Int) = (386116319319358429456335371054277056677621505615 : Int) * 7 * 382979380446198057849130562901604373027865339459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH4)) = N3.frac (386116319319358429456335371054277056677621505615) (2680855663123386404943913940311230611195057376213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2680855663123386404943913940311230611195057376213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2680855663123386404943913940311230611195057376213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (386116319319358429456335371054277056677621505615 : Int) * 2680855663123386404943913940311230611195057376213 = (386116319319358429456335371054277056677621505615 : Int) * 2680855663123386404943913940311230611195057376213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH4)) = q11EdgeS003G008082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 3 2 q11EdgeS003G008082P07LogH4 q11EdgeS003G008082P07LogH3 q11EdgeS003G008082P07LogH4_exact hBridge32
theorem q11EdgeS003G008082P07LogH2_exact : hsum (q11EdgeS003G008082P07LogY ^ 2) 2 4 = q11EdgeS003G008082P07LogH2 := by
  have hBridge1 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt2 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge6 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge8 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P07LogH2 = N3.frac (167995264012201595870914309236277078082025076813312084703321647231795552) (833707167915725479572507840280951108169150542434323550508508591082347385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P07LogH3 = N3.frac (386116319319358429456335371054277056677621505615) (2680855663123386404943913940311230611195057376213) := rfl
  have hInt19 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2680855663123386404943913940311230611195057376213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166741433583145095914501568056190221633830108486864710101701718216469477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649457361070227929041 : Int) * (386116319319358429456335371054277056677621505615 : Int) * (166741433583145095914501568056190221633830108486864710101701718216469477 : Int) = (250766085811299991282548236017371289638993665289474920323985803065215 : Int) * 62197094710007451826129 * 2680855663123386404943913940311230611195057376213 := rfl
  have hBridge23 : ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH3) = N3.frac (250766085811299991282548236017371289638993665289474920323985803065215) (166741433583145095914501568056190221633830108486864710101701718216469477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166741433583145095914501568056190221633830108486864710101701718216469477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (833707167915725479572507840280951108169150542434323550508508591082347385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166741433583145095914501568056190221633830108486864710101701718216469477 + (250766085811299991282548236017371289638993665289474920323985803065215 : Int) * 5) * (833707167915725479572507840280951108169150542434323550508508591082347385 : Int) = (167995264012201595870914309236277078082025076813312084703321647231795552 : Int) * 5 * 166741433583145095914501568056190221633830108486864710101701718216469477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH3)) = N3.frac (167995264012201595870914309236277078082025076813312084703321647231795552) (833707167915725479572507840280951108169150542434323550508508591082347385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (833707167915725479572507840280951108169150542434323550508508591082347385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (833707167915725479572507840280951108169150542434323550508508591082347385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167995264012201595870914309236277078082025076813312084703321647231795552 : Int) * 833707167915725479572507840280951108169150542434323550508508591082347385 = (167995264012201595870914309236277078082025076813312084703321647231795552 : Int) * 833707167915725479572507840280951108169150542434323550508508591082347385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH3)) = q11EdgeS003G008082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 2 3 q11EdgeS003G008082P07LogH3 q11EdgeS003G008082P07LogH2 q11EdgeS003G008082P07LogH3_exact hBridge32
theorem q11EdgeS003G008082P07LogH1_exact : hsum (q11EdgeS003G008082P07LogY ^ 2) 1 5 = q11EdgeS003G008082P07LogH1 := by
  have hBridge1 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt2 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge6 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge8 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P07LogH1 = N3.frac (17393826988593148543797668607823586149750904391533662632047863639066581238512812631649608033187) (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P07LogH2 = N3.frac (167995264012201595870914309236277078082025076813312084703321647231795552) (833707167915725479572507840280951108169150542434323550508508591082347385) := rfl
  have hInt19 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (833707167915725479572507840280951108169150542434323550508508591082347385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649457361070227929041 : Int) * (167995264012201595870914309236277078082025076813312084703321647231795552 : Int) * (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 : Int) = (109105760837660679734585458566739965300779745465555229672855600434067548672252044104875425632 : Int) * 62197094710007451826129 * 833707167915725479572507840280951108169150542434323550508508591082347385 := rfl
  have hBridge23 : ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH2) = N3.frac (109105760837660679734585458566739965300779745465555229672855600434067548672252044104875425632) (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 + (109105760837660679734585458566739965300779745465555229672855600434067548672252044104875425632 : Int) * 3) * (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 : Int) = (17393826988593148543797668607823586149750904391533662632047863639066581238512812631649608033187 : Int) * 3 * 51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH2)) = N3.frac (17393826988593148543797668607823586149750904391533662632047863639066581238512812631649608033187) (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17393826988593148543797668607823586149750904391533662632047863639066581238512812631649608033187 : Int) * 51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 = (17393826988593148543797668607823586149750904391533662632047863639066581238512812631649608033187 : Int) * 51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH2)) = q11EdgeS003G008082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 1 4 q11EdgeS003G008082P07LogH2 q11EdgeS003G008082P07LogH1 q11EdgeS003G008082P07LogH2_exact hBridge32
theorem q11EdgeS003G008082P07LogH0_exact : hsum (q11EdgeS003G008082P07LogY ^ 2) 0 6 = q11EdgeS003G008082P07LogH0 := by
  have hBridge1 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt2 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge6 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge8 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P07LogH0 = N3.frac (3236474878691276902225436149184607333165812232207457794014024314232279496776447990168999012546644456476591010164497452) (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P07LogH1 = N3.frac (17393826988593148543797668607823586149750904391533662632047863639066581238512812631649608033187) (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665) := rfl
  have hInt19 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649457361070227929041 : Int) * (17393826988593148543797668607823586149750904391533662632047863639066581238512812631649608033187 : Int) * (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 : Int) = (11296548974923815803442177124342245366024841239059620189108320885202329014616654759131359211782846583237120209083667 : Int) * 62197094710007451826129 * 51854163683266463592189249447770538553350373938204322207125024115897541069521681762634197822665 := rfl
  have hBridge23 : ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH1) = N3.frac (11296548974923815803442177124342245366024841239059620189108320885202329014616654759131359211782846583237120209083667) (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 + (11296548974923815803442177124342245366024841239059620189108320885202329014616654759131359211782846583237120209083667 : Int) * 1) * (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 : Int) = (3236474878691276902225436149184607333165812232207457794014024314232279496776447990168999012546644456476591010164497452 : Int) * 1 * 3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH1)) = N3.frac (3236474878691276902225436149184607333165812232207457794014024314232279496776447990168999012546644456476591010164497452) (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3236474878691276902225436149184607333165812232207457794014024314232279496776447990168999012546644456476591010164497452 : Int) * 3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 = (3236474878691276902225436149184607333165812232207457794014024314232279496776447990168999012546644456476591010164497452 : Int) * 3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P07LogY ^ 2) * q11EdgeS003G008082P07LogH1)) = q11EdgeS003G008082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 0 5 q11EdgeS003G008082P07LogH1 q11EdgeS003G008082P07LogH0 q11EdgeS003G008082P07LogH1_exact hBridge32
theorem q11EdgeS003G008082P07LogP0_exact : (q11EdgeS003G008082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P07LogP0 := by
  have hBridge1 : q11EdgeS003G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082P07LogP1_exact : (q11EdgeS003G008082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P07LogP1 := by
  have hBridge1 : q11EdgeS003G008082P07LogP1 = N3.frac (649457361070227929041) (62197094710007451826129) := rfl
  have hBridge2 : q11EdgeS003G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt4 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge8 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge10 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (649457361070227929041 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 1 * 62197094710007451826129 := rfl
  have hBridge15 : (q11EdgeS003G008082P07LogP0 * (q11EdgeS003G008082P07LogY ^ 2)) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (649457361070227929041 : Int) * 62197094710007451826129 = (649457361070227929041 : Int) * 62197094710007451826129 := rfl
  have hBridge19 : (q11EdgeS003G008082P07LogP0 * (q11EdgeS003G008082P07LogY ^ 2)) = q11EdgeS003G008082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 0 q11EdgeS003G008082P07LogP0 q11EdgeS003G008082P07LogP1 q11EdgeS003G008082P07LogP0_exact hBridge19
theorem q11EdgeS003G008082P07LogP2_exact : (q11EdgeS003G008082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P07LogP2 := by
  have hBridge1 : q11EdgeS003G008082P07LogP2 = N3.frac (421794863848304411931858203619387731179681) (3868478590365636947971015786884892656847124641) := rfl
  have hBridge2 : q11EdgeS003G008082P07LogP1 = N3.frac (649457361070227929041) (62197094710007451826129) := rfl
  have hBridge3 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt4 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge8 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge10 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge9.trans hBridge8
  have hInt11 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3868478590365636947971015786884892656847124641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (649457361070227929041 : Int) * (649457361070227929041 : Int) * (3868478590365636947971015786884892656847124641 : Int) = (421794863848304411931858203619387731179681 : Int) * 62197094710007451826129 * 62197094710007451826129 := rfl
  have hBridge15 : (q11EdgeS003G008082P07LogP1 * (q11EdgeS003G008082P07LogY ^ 2)) = N3.frac (421794863848304411931858203619387731179681) (3868478590365636947971015786884892656847124641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3868478590365636947971015786884892656847124641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3868478590365636947971015786884892656847124641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421794863848304411931858203619387731179681 : Int) * 3868478590365636947971015786884892656847124641 = (421794863848304411931858203619387731179681 : Int) * 3868478590365636947971015786884892656847124641 := rfl
  have hBridge19 : (q11EdgeS003G008082P07LogP1 * (q11EdgeS003G008082P07LogY ^ 2)) = q11EdgeS003G008082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 1 q11EdgeS003G008082P07LogP1 q11EdgeS003G008082P07LogP2 q11EdgeS003G008082P07LogP1_exact hBridge19
theorem q11EdgeS003G008082P07LogP3_exact : (q11EdgeS003G008082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P07LogP3 := by
  have hBridge1 : q11EdgeS003G008082P07LogP3 = N3.frac (273937779187895867466118519178165975978789130038993620489015921) (240608129268607642012267774972857462675079521626067402744158323544689) := rfl
  have hBridge2 : q11EdgeS003G008082P07LogP2 = N3.frac (421794863848304411931858203619387731179681) (3868478590365636947971015786884892656847124641) := rfl
  have hBridge3 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt4 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge8 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge10 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge9.trans hBridge8
  have hInt11 : (3868478590365636947971015786884892656847124641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (240608129268607642012267774972857462675079521626067402744158323544689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (421794863848304411931858203619387731179681 : Int) * (649457361070227929041 : Int) * (240608129268607642012267774972857462675079521626067402744158323544689 : Int) = (273937779187895867466118519178165975978789130038993620489015921 : Int) * 3868478590365636947971015786884892656847124641 * 62197094710007451826129 := rfl
  have hBridge15 : (q11EdgeS003G008082P07LogP2 * (q11EdgeS003G008082P07LogY ^ 2)) = N3.frac (273937779187895867466118519178165975978789130038993620489015921) (240608129268607642012267774972857462675079521626067402744158323544689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (240608129268607642012267774972857462675079521626067402744158323544689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240608129268607642012267774972857462675079521626067402744158323544689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (273937779187895867466118519178165975978789130038993620489015921 : Int) * 240608129268607642012267774972857462675079521626067402744158323544689 = (273937779187895867466118519178165975978789130038993620489015921 : Int) * 240608129268607642012267774972857462675079521626067402744158323544689 := rfl
  have hBridge19 : (q11EdgeS003G008082P07LogP2 * (q11EdgeS003G008082P07LogY ^ 2)) = q11EdgeS003G008082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 2 q11EdgeS003G008082P07LogP2 q11EdgeS003G008082P07LogP3 q11EdgeS003G008082P07LogP2_exact hBridge19
theorem q11EdgeS003G008082P07LogP4_exact : (q11EdgeS003G008082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P07LogP4 := by
  have hBridge1 : q11EdgeS003G008082P07LogP4 = N3.frac (177910907168809656145807767965187275415714018168169537404112375082398774819907261761) (14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881) := rfl
  have hBridge2 : q11EdgeS003G008082P07LogP3 = N3.frac (273937779187895867466118519178165975978789130038993620489015921) (240608129268607642012267774972857462675079521626067402744158323544689) := rfl
  have hBridge3 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt4 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge8 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge10 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge9.trans hBridge8
  have hInt11 : (240608129268607642012267774972857462675079521626067402744158323544689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (273937779187895867466118519178165975978789130038993620489015921 : Int) * (649457361070227929041 : Int) * (14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881 : Int) = (177910907168809656145807767965187275415714018168169537404112375082398774819907261761 : Int) * 240608129268607642012267774972857462675079521626067402744158323544689 * 62197094710007451826129 := rfl
  have hBridge15 : (q11EdgeS003G008082P07LogP3 * (q11EdgeS003G008082P07LogY ^ 2)) = N3.frac (177910907168809656145807767965187275415714018168169537404112375082398774819907261761) (14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177910907168809656145807767965187275415714018168169537404112375082398774819907261761 : Int) * 14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881 = (177910907168809656145807767965187275415714018168169537404112375082398774819907261761 : Int) * 14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881 := rfl
  have hBridge19 : (q11EdgeS003G008082P07LogP3 * (q11EdgeS003G008082P07LogY ^ 2)) = q11EdgeS003G008082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 3 q11EdgeS003G008082P07LogP3 q11EdgeS003G008082P07LogP4 q11EdgeS003G008082P07LogP3_exact hBridge19
theorem q11EdgeS003G008082P07LogP5_exact : (q11EdgeS003G008082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P07LogP5 := by
  have hBridge1 : q11EdgeS003G008082P07LogP5 = N3.frac (115545548275465415356044846936214265240555569106376329807328808746130665063046898174153057454152120701201) (930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649) := rfl
  have hBridge2 : q11EdgeS003G008082P07LogP4 = N3.frac (177910907168809656145807767965187275415714018168169537404112375082398774819907261761) (14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881) := rfl
  have hBridge3 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt4 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge8 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge10 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge9.trans hBridge8
  have hInt11 : (14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177910907168809656145807767965187275415714018168169537404112375082398774819907261761 : Int) * (649457361070227929041 : Int) * (930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649 : Int) = (115545548275465415356044846936214265240555569106376329807328808746130665063046898174153057454152120701201 : Int) * 14965126604117305510011327401953979380476298394864162253138535098383128735792693149389378881 * 62197094710007451826129 := rfl
  have hBridge15 : (q11EdgeS003G008082P07LogP4 * (q11EdgeS003G008082P07LogY ^ 2)) = N3.frac (115545548275465415356044846936214265240555569106376329807328808746130665063046898174153057454152120701201) (930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115545548275465415356044846936214265240555569106376329807328808746130665063046898174153057454152120701201 : Int) * 930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649 = (115545548275465415356044846936214265240555569106376329807328808746130665063046898174153057454152120701201 : Int) * 930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649 := rfl
  have hBridge19 : (q11EdgeS003G008082P07LogP4 * (q11EdgeS003G008082P07LogY ^ 2)) = q11EdgeS003G008082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 4 q11EdgeS003G008082P07LogP4 q11EdgeS003G008082P07LogP5 q11EdgeS003G008082P07LogP4_exact hBridge19
theorem q11EdgeS003G008082P07LogP6_exact : (q11EdgeS003G008082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P07LogP6 := by
  have hBridge1 : q11EdgeS003G008082P07LogP6 = N3.frac (75041906866396394269198586799716561294735411758165988732153375257886841475399661636782958460484588182318862233984610991478241) (57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721) := rfl
  have hBridge2 : q11EdgeS003G008082P07LogP5 = N3.frac (115545548275465415356044846936214265240555569106376329807328808746130665063046898174153057454152120701201) (930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649) := rfl
  have hBridge3 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hInt4 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge8 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge10 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge9.trans hBridge8
  have hInt11 : (930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115545548275465415356044846936214265240555569106376329807328808746130665063046898174153057454152120701201 : Int) * (649457361070227929041 : Int) * (57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721 : Int) = (75041906866396394269198586799716561294735411758165988732153375257886841475399661636782958460484588182318862233984610991478241 : Int) * 930787396743536244277631737968330472669491310524790237756108511788478259094323617722905527657968718583940516581649 * 62197094710007451826129 := rfl
  have hBridge15 : (q11EdgeS003G008082P07LogP5 * (q11EdgeS003G008082P07LogY ^ 2)) = N3.frac (75041906866396394269198586799716561294735411758165988732153375257886841475399661636782958460484588182318862233984610991478241) (57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75041906866396394269198586799716561294735411758165988732153375257886841475399661636782958460484588182318862233984610991478241 : Int) * 57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721 = (75041906866396394269198586799716561294735411758165988732153375257886841475399661636782958460484588182318862233984610991478241 : Int) * 57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721 := rfl
  have hBridge19 : (q11EdgeS003G008082P07LogP5 * (q11EdgeS003G008082P07LogY ^ 2)) = q11EdgeS003G008082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07LogY ^ 2) 5 q11EdgeS003G008082P07LogP5 q11EdgeS003G008082P07LogP6 q11EdgeS003G008082P07LogP5_exact hBridge19
def q11EdgeS003G008082P07LogPositive : QI := ⟨((536627509691 : Rat) / 1099511627776), ((268313754847 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082P07LogPositive_exact : logPos q11EdgeS003G008082P07LogArgument q11EdgeS003G008082P07LogK = q11EdgeS003G008082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082P07LogArgument q11EdgeS003G008082P07LogK q11EdgeS003G008082P07LogDown q11EdgeS003G008082P07LogUp q11EdgeS003G008082P07LogY q11EdgeS003G008082P07LogH0 q11EdgeS003G008082P07LogP6 q11EdgeS003G008082P07LogPositive
    q11EdgeS003G008082P07LogDown_exact q11EdgeS003G008082P07LogUp_exact q11EdgeS003G008082P07LogY_exact q11EdgeS003G008082P07LogH0_exact q11EdgeS003G008082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P07LogDown = N3.frac (111954500151) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G008082P07LogUp = N3.frac (895636001209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082P07LogY = N3.frac (-25484453321) (249393453623) := rfl
  have hBridge7 : q11EdgeS003G008082P07LogH0 = N3.frac (3236474878691276902225436149184607333165812232207457794014024314232279496776447990168999012546644456476591010164497452) (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785) := rfl
  have hBridge8 : q11EdgeS003G008082P07LogP6 = N3.frac (75041906866396394269198586799716561294735411758165988732153375257886841475399661636782958460484588182318862233984610991478241) (57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (111954500151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111954500150 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (249393453623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249393453622 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25484453321 : Int) * 1 < (0 : Int) * 249393453623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25484453320 rfl
  have hBridge16 : q11EdgeS003G008082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082P07LogY) = N3.frac (25484453321) (249393453623) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25484453321) (249393453623))
  have hInt18 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25484453321 : Int) * (3236474878691276902225436149184607333165812232207457794014024314232279496776447990168999012546644456476591010164497452 : Int) * (804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 : Int) = (-82479792970596983784649608562761117793778436984741770939628035855411562787024758777646122236540053986261099727745371846917438092 : Int) * 249393453623 * 3225178329716353086421993972060265087799787390968398173824915993347077167761831335409867653334861609893353889955413785 := rfl
  have hBridge22 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0) = N3.frac (-82479792970596983784649608562761117793778436984741770939628035855411562787024758777646122236540053986261099727745371846917438092) (804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-82479792970596983784649608562761117793778436984741770939628035855411562787024758777646122236540053986261099727745371846917438092 : Int) * (804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 : Int) = (-164959585941193967569299217125522235587556873969483541879256071710823125574049517555292244473080107972522199455490743693834876184 : Int) * 1 * 804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) = N3.frac (-164959585941193967569299217125522235587556873969483541879256071710823125574049517555292244473080107972522199455490743693834876184) (804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14437953619775619529643430607940234786362753505693641944997154626581476181117861396203077891526421805101249787261201112166226404261910962191704100183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25484453321 : Int) * (75041906866396394269198586799716561294735411758165988732153375257886841475399661636782958460484588182318862233984610991478241 : Int) * (14437953619775619529643430607940234786362753505693641944997154626581476181117861396203077891526421805101249787261201112166226404261910962191704100183 : Int) = (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361 : Int) * 249393453623 * 57892271870139005431497154113815119972118649654623143656329006073341088859403069561713657152735334230875485578307356756798034889780106721 := rfl
  have hBridge32 : ((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) = N3.frac (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361) (14437953619775619529643430607940234786362753505693641944997154626581476181117861396203077891526421805101249787261201112166226404261910962191704100183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (249393453623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25484453321 : Int) * (-25484453321 : Int) * (62197094710007451826129 : Int) = (649457361070227929041 : Int) * 249393453623 * 249393453623 := rfl
  have hBridge37 : (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) = N3.frac (649457361070227929041) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082P07LogY ^ 2) = (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogY) := pow_two q11EdgeS003G008082P07LogY
  have hBridge39 : (q11EdgeS003G008082P07LogY ^ 2) = N3.frac (649457361070227929041) (62197094710007451826129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 62197094710007451826129 - (649457361070227929041 : Int) * 1) * (62197094710007451826129 : Int) = (61547637348937223897088 : Int) * 1 * 62197094710007451826129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2)) = N3.frac (61547637348937223897088) (62197094710007451826129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14437953619775619529643430607940234786362753505693641944997154626581476181117861396203077891526421805101249787261201112166226404261910962191704100183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62197094710007451826129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14287193599538772434366765626391357183390801091949871353743614934938155973915892126639971285560079688378205265253465570416314805987066623977666379776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (61547637348937223897088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361 : Int) * 62197094710007451826129 * (14287193599538772434366765626391357183390801091949871353743614934938155973915892126639971285560079688378205265253465570416314805987066623977666379776 : Int) = (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361 : Int) * 14437953619775619529643430607940234786362753505693641944997154626581476181117861396203077891526421805101249787261201112166226404261910962191704100183 * (61547637348937223897088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))) = N3.frac (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361) (14287193599538772434366765626391357183390801091949871353743614934938155973915892126639971285560079688378205265253465570416314805987066623977666379776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14287193599538772434366765626391357183390801091949871353743614934938155973915892126639971285560079688378205265253465570416314805987066623977666379776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7143596799769386217183382813195678591695400545974935676871807467469077986957946063319985642780039844189102632626732785208157402993533311988833189888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361 : Int) * (7143596799769386217183382813195678591695400545974935676871807467469077986957946063319985642780039844189102632626732785208157402993533311988833189888 : Int) = (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361 : Int) * 1 * 14287193599538772434366765626391357183390801091949871353743614934938155973915892126639971285560079688378205265253465570416314805987066623977666379776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2)))) = N3.frac (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361) (7143596799769386217183382813195678591695400545974935676871807467469077986957946063319985642780039844189102632626732785208157402993533311988833189888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G008082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G008082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G008082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G008082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((895636001209 : Int) * 137438953472 - (111954500151 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G008082P07LogUp - q11EdgeS003G008082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (895636001208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (111954500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (895636001208 : Int) = (1 : Int) * 1099511627776 * (111954500151 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082P07LogUp - q11EdgeS003G008082P07LogDown) / q11EdgeS003G008082P07LogDown) = N3.frac (1) (895636001208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7143596799769386217183382813195678591695400545974935676871807467469077986957946063319985642780039844189102632626732785208157402993533311988833189888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-164959585941193967569299217125522235587556873969483541879256071710823125574049517555292244473080107972522199455490743693834876184 : Int) * 7143596799769386217183382813195678591695400545974935676871807467469077986957946063319985642780039844189102632626732785208157402993533311988833189888 - (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361 : Int) * 804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055) * (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 : Int) = (-1692145462125450430291472102215849174309299840939257057729140405976141484416187184553103689436180917496073224055825312079744009436694828564381939748987 : Int) * 804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 * 7143596799769386217183382813195678591695400545974935676871807467469077986957946063319985642780039844189102632626732785208157402993533311988833189888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))))) = N3.frac (-1692145462125450430291472102215849174309299840939257057729140405976141484416187184553103689436180917496073224055825312079744009436694828564381939748987) (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1692145462125450430291472102215849174309299840939257057729140405976141484416187184553103689436180917496073224055825312079744009436694828564381939748987 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640) * (786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 : Int) = (384036153385011055191837695946806234254086376042747708241970987822997629835662280836567450394947447765478710897074986970935972224845424526822183476960835205148100213 : Int) * 8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))))) + ((q11EdgeS003G008082P07LogK : Rat) * L2.lo)) = N3.frac (384036153385011055191837695946806234254086376042747708241970987822997629835662280836567450394947447765478710897074986970935972224845424526822183476960835205148100213) (786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7143596799769386217183382813195678591695400545974935676871807467469077986957946063319985642780039844189102632626732785208157402993533311988833189888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-164959585941193967569299217125522235587556873969483541879256071710823125574049517555292244473080107972522199455490743693834876184 : Int) * 7143596799769386217183382813195678591695400545974935676871807467469077986957946063319985642780039844189102632626732785208157402993533311988833189888 + (1912401972655508293236103293376543482346319923996695680414374663572213548679949446801789761494501510572213282139810598644670761551688361 : Int) * 804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055) * (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 : Int) = (-1692145462121032781734637878058473775701600025495037058704708038954384278943335371255653006214068783147020925566403499398001046953825639105197539635077 : Int) * 804338362198019906203276464678197278935282299798737379022402079308675266180812473857088986298535650196061271330522133327172393055 * 7143596799769386217183382813195678591695400545974935676871807467469077986957946063319985642780039844189102632626732785208157402993533311988833189888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))))) = N3.frac (-1692145462121032781734637878058473775701600025495037058704708038954384278943335371255653006214068783147020925566403499398001046953825639105197539635077) (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (895636001208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1692145462121032781734637878058473775701600025495037058704708038954384278943335371255653006214068783147020925566403499398001046953825639105197539635077 : Int) * 895636001208 + (1 : Int) * 8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640) * (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 : Int) = (-1692145462111820496506481349596873615851361741555668452896272720487733683258020281769437847819601977349916918338984355002329647035840686848330119556997 : Int) * 8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 * 895636001208 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))))) + ((q11EdgeS003G008082P07LogUp - q11EdgeS003G008082P07LogDown) / q11EdgeS003G008082P07LogDown)) = N3.frac (-1692145462111820496506481349596873615851361741555668452896272720487733683258020281769437847819601977349916918338984355002329647035840686848330119556997) (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1692145462111820496506481349596873615851361741555668452896272720487733683258020281769437847819601977349916918338984355002329647035840686848330119556997 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640) * (786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 : Int) = (384036153386310906971130909497632230609027258394892866399918134536159942521147533255904973539813949368537610693966380927831111532014196087774107037336767037971577227 : Int) * 8250854303733641080846807149241008773408187630601050706786937624926785074936427703134583417410946020038413540683876366915421800457530975347102334320640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))))) + ((q11EdgeS003G008082P07LogUp - q11EdgeS003G008082P07LogDown) / q11EdgeS003G008082P07LogDown)) + ((q11EdgeS003G008082P07LogK : Rat) * L2.hi)) = N3.frac (384036153386310906971130909497632230609027258394892866399918134536159942521147533255904973539813949368537610693966380927831111532014196087774107037336767037971577227) (786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (536627509691 : Int) * 786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 ≤ (384036153385011055191837695946806234254086376042747708241970987822997629835662280836567450394947447765478710897074986970935972224845424526822183476960835205148100213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464879517825198848770715118649082035296461479299262717786212274640810710742284583404426213433127167964312833924264977917929150151037269991027885812874560349602316288 rfl
  have hInt115 : (384036153385011055191837695946806234254086376042747708241970987822997629835662280836567450394947447765478710897074986970935972224845424526822183476960835205148100213 : Int) * 1099511627776 < ((536627509691 : Int)+1) * 786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321983265962875747715072001143952401254459734861756674874590340041080260912266703591898651661147927025312480853478968817016318795184174648855378187125439650397683711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))))) + ((q11EdgeS003G008082P07LogK : Rat) * L2.lo))) = N3.frac (536627509691) 1099511627776 := root129_rdn_cert (536627509691 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((536627509694 : Int)-1) * 786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 < (384036153386310906971130909497632230609027258394892866399918134536159942521147533255904973539813949368537610693966380927831111532014196087774107037336767037971577227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320356095967260777857813040621105377451453542658656925628389630591612583461224221980018319038381314468794558600241283015455097195140254658527581813430878080862257151 rfl
  have hInt119 : (384036153386310906971130909497632230609027258394892866399918134536159942521147533255904973539813949368537610693966380927831111532014196087774107037336767037971577227 : Int) * 1099511627776 ≤ (536627509694 : Int) * 786862783788074596485787119793034436550921214161019392660802614681890971654551286996324865094275094989625314777743946734945468946221444639883264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466506687820813818627974079171929059099467671502362467032412984090278388193327065016306546055893780520830756177502663719490371751081189981355682186569121919137742848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))))) + ((q11EdgeS003G008082P07LogUp - q11EdgeS003G008082P07LogDown) / q11EdgeS003G008082P07LogDown)) + ((q11EdgeS003G008082P07LogK : Rat) * L2.hi))) = N3.frac (536627509694) 1099511627776 := root129_rup_cert (536627509694 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082P07LogPositive.lo = N3.frac (536627509691) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G008082P07LogPositive.hi = N3.frac (268313754847) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (536627509691 : Int) * 1099511627776 = (536627509691 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))))) + ((q11EdgeS003G008082P07LogK : Rat) * L2.lo))) = q11EdgeS003G008082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (536627509694 : Int) * 549755813888 = (268313754847 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082P07LogY * q11EdgeS003G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P07LogY) * q11EdgeS003G008082P07LogP6) / ((1 : Rat) - (q11EdgeS003G008082P07LogY ^ 2))))) + ((q11EdgeS003G008082P07LogUp - q11EdgeS003G008082P07LogDown) / q11EdgeS003G008082P07LogDown)) + ((q11EdgeS003G008082P07LogK : Rat) * L2.hi))) = q11EdgeS003G008082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082P07LogValue : QI := ⟨((536627509691 : Rat) / 1099511627776), ((268313754847 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082P07LogValue_exact : logI q11EdgeS003G008082P07LogArgument = q11EdgeS003G008082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082P07LogArgument q11EdgeS003G008082P07LogK q11EdgeS003G008082P07LogPositive q11EdgeS003G008082P07LogValue q11EdgeS003G008082P07LogK_exact q11EdgeS003G008082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P07LogArgument = N3.frac (10387031378002389875238599799689) (6375727283618384842127625390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6375727283618384842127625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6375727283618384842127625390624 rfl
  have hInt7 : (0 : Int) * 6375727283618384842127625390625 < (10387031378002389875238599799689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10387031378002389875238599799688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P07LogPositive.lo = N3.frac (536627509691) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G008082P07LogPositive.hi = N3.frac (268313754847) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G008082P07LogValue.lo = N3.frac (536627509691) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G008082P07LogValue.hi = N3.frac (268313754847) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (536627509691 : Int) * 1099511627776 = (536627509691 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G008082P07LogPositive.lo = q11EdgeS003G008082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (268313754847 : Int) * 549755813888 = (268313754847 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G008082P07LogPositive.hi = q11EdgeS003G008082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082P07AtanMagnitude : Rat := ((3171594171970883 : Rat) / 572731862500000)
def q11EdgeS003G008082P07AtanReduced : Rat := ((572731862500000 : Rat) / 3171594171970883)
def q11EdgeS003G008082P07AtanRatio : Rat := ((-880666721970883 : Rat) / 13259108550383532)
def q11EdgeS003G008082P07AtanDown : Rat := ((-73029291323 : Rat) / 1099511627776)
def q11EdgeS003G008082P07AtanUp : Rat := ((-36514645661 : Rat) / 549755813888)
def q11EdgeS003G008082P07AtanIndex : Nat := 1
theorem q11EdgeS003G008082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082P07AtanArgument = q11EdgeS003G008082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082P07AtanArgument = N3.frac (3171594171970883) (572731862500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (572731862500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572731862499999 rfl
  have hInt5 : (0 : Int) * 572731862500000 ≤ (3171594171970883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3171594171970883 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082P07AtanMagnitude = N3.frac (3171594171970883) (572731862500000) := rfl
  have hInt8 : (572731862500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (572731862500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3171594171970883 : Int) * 572731862500000 = (3171594171970883 : Int) * 572731862500000 := rfl
  have hBridge11 : q11EdgeS003G008082P07AtanArgument = q11EdgeS003G008082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082P07AtanMagnitude = q11EdgeS003G008082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G008082P07AtanMagnitude = N3.frac (3171594171970883) (572731862500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (572731862500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572731862499999 rfl
  have hInt5 : (1 : Int) * 572731862500000 < (3171594171970883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2598862309470882 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (572731862500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 572731862500000 * (3171594171970883 : Int) = (572731862500000 : Int) * 1 * (3171594171970883 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082P07AtanMagnitude) = N3.frac (572731862500000) (3171594171970883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082P07AtanReduced = N3.frac (572731862500000) (3171594171970883) := rfl
  have hInt14 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (572731862500000 : Int) * 3171594171970883 = (572731862500000 : Int) * 3171594171970883 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082P07AtanMagnitude) = q11EdgeS003G008082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082P07AtanIndex_exact : atIdx q11EdgeS003G008082P07AtanReduced = q11EdgeS003G008082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G008082P07AtanReduced = N3.frac (572731862500000) (3171594171970883) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3171594171970883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3171594171970882 rfl
  have hInt12 : (1 : Int) * 3171594171970883 ≤ (572731862500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1410260728029117 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G008082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3171594171970883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3171594171970882 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (572731862500000 : Int) * 8 < (3 : Int) * 3171594171970883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4932927615912648 rfl
  have hBridge25 : q11EdgeS003G008082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G008082P07AtanIndex]
theorem q11EdgeS003G008082P07AtanRatio_exact : (q11EdgeS003G008082P07AtanReduced - (q11EdgeS003G008082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082P07AtanReduced * ((q11EdgeS003G008082P07AtanIndex : Rat) / 4)) = q11EdgeS003G008082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G008082P07AtanReduced = N3.frac (572731862500000) (3171594171970883) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G008082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G008082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G008082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12686376687883532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((572731862500000 : Int) * 4 - (1 : Int) * 3171594171970883) * (12686376687883532 : Int) = (-880666721970883 : Int) * 3171594171970883 * 4 := rfl
  have hBridge16 : (q11EdgeS003G008082P07AtanReduced - ((q11EdgeS003G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-880666721970883) (12686376687883532) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (572731862500000 : Int) * (1 : Int) * (3171594171970883 : Int) = (143182965625000 : Int) * 3171594171970883 * 4 := rfl
  have hBridge22 : (q11EdgeS003G008082P07AtanReduced * ((q11EdgeS003G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (143182965625000) (3171594171970883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3171594171970883 + (143182965625000 : Int) * 1) * (3171594171970883 : Int) = (3314777137595883 : Int) * 1 * 3171594171970883 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082P07AtanReduced * ((q11EdgeS003G008082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3314777137595883) (3171594171970883) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12686376687883532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3171594171970883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13259108550383532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3314777137595883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-880666721970883 : Int) * 3171594171970883 * (13259108550383532 : Int) = (-880666721970883 : Int) * 12686376687883532 * (3314777137595883 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P07AtanReduced - ((q11EdgeS003G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P07AtanReduced * ((q11EdgeS003G008082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-880666721970883) (13259108550383532) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082P07AtanRatio = N3.frac (-880666721970883) (13259108550383532) := rfl
  have hInt35 : (13259108550383532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13259108550383532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-880666721970883 : Int) * 13259108550383532 = (-880666721970883 : Int) * 13259108550383532 := rfl
  have hBridge38 : ((q11EdgeS003G008082P07AtanReduced - ((q11EdgeS003G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P07AtanReduced * ((q11EdgeS003G008082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082P07AtanDown_exact : rdn q11EdgeS003G008082P07AtanRatio = q11EdgeS003G008082P07AtanDown := by
  have hBridge1 : q11EdgeS003G008082P07AtanRatio = N3.frac (-880666721970883) (13259108550383532) := rfl
  have hInt2 : 0 < (13259108550383532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-73029291323 : Int) * 13259108550383532 ≤ (-880666721970883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6879591603646628 rfl
  have hInt4 : (-880666721970883 : Int) * 1099511627776 < ((-73029291323 : Int)+1) * 13259108550383532 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6379516946736903 rfl
  have hBridge5 : (rdn q11EdgeS003G008082P07AtanRatio) = N3.frac (-73029291323) 1099511627776 := root129_rdn_cert (-73029291323 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73029291323 : Int) * 1099511627776 = (-73029291323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082P07AtanRatio) = q11EdgeS003G008082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082P07AtanUp_exact : rup q11EdgeS003G008082P07AtanRatio = q11EdgeS003G008082P07AtanUp := by
  have hBridge1 : q11EdgeS003G008082P07AtanRatio = N3.frac (-880666721970883) (13259108550383532) := rfl
  have hInt2 : 0 < (13259108550383532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-73029291322 : Int)-1) * 13259108550383532 < (-880666721970883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6879591603646627 rfl
  have hInt4 : (-880666721970883 : Int) * 1099511627776 ≤ (-73029291322 : Int) * 13259108550383532 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6379516946736904 rfl
  have hBridge5 : (rup q11EdgeS003G008082P07AtanRatio) = N3.frac (-73029291322) 1099511627776 := root129_rup_cert (-73029291322 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P07AtanUp = N3.frac (-36514645661) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73029291322 : Int) * 549755813888 = (-36514645661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082P07AtanRatio) = q11EdgeS003G008082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082P07AtanH0 : Rat := ((8934373003431232141934798230108378666640783943405997829707015949952072246781731318406190351912587023353639051365047867156253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G008082P07AtanH1 : Rat := ((2460555335394258343427528902689322482078868679975655041488531136668547576720926026561627180396541403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G008082P07AtanH2 : Rat := ((1220579883057953063265459589194902253401086629249926118484165827008806562413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G008082P07AtanH3 : Rat := ((144193993729085129452186604465068850314791634197199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G008082P07AtanH4 : Rat := ((13250184519240664493954975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G008082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P07AtanP1 : Rat := ((5333277391139603090329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G008082P07AtanP2 : Rat := ((28443847730840850891750261926107406933328241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G008082P07AtanP3 : Rat := ((151698930019911012524246757335000978051735933960568614308929681289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G008082P07AtanP4 : Rat := ((809052473735260222357865357049788399573133969746429514221966197615031309207297448154081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G008082P07AtanP5 : Rat := ((4314901266417830888974600452629924635581310898758655097795254430005645340394045492679584356723296364152982649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G008082P07AtanP6 : Rat := ((23012565369185858590686112707119311066154899213000945351461961100229767529227677371568451142357918665135422927910474873323116701521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G008082P07AtanH6_exact : hsum (-q11EdgeS003G008082P07AtanDown ^ 2) 6 0 = q11EdgeS003G008082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge8 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (-5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082P07AtanH5_exact : hsum (-q11EdgeS003G008082P07AtanDown ^ 2) 5 1 = q11EdgeS003G008082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge8 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (-5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5333277391139603090329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH6)) = q11EdgeS003G008082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P07AtanDown ^ 2) 5 0 q11EdgeS003G008082P07AtanH6 q11EdgeS003G008082P07AtanH5 q11EdgeS003G008082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fb95c368c68097e8 : q11EdgeS003G008082P07AtanH4 = N3.frac (13250184519240664493954975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanH4_exact : hsum (-q11EdgeS003G008082P07AtanDown ^ 2) 4 2 = q11EdgeS003G008082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge8 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (-5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P07AtanH4 = N3.frac (13250184519240664493954975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb95c368c68097e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5333277391139603090329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5333277391139603090329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH5) = N3.frac (-5333277391139603090329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5333277391139603090329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13250184519240664493954975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH5)) = N3.frac (13250184519240664493954975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13250184519240664493954975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13250184519240664493954975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH5)) = q11EdgeS003G008082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P07AtanDown ^ 2) 4 1 q11EdgeS003G008082P07AtanH5 q11EdgeS003G008082P07AtanH4 q11EdgeS003G008082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0a4467fdc52182e4 : q11EdgeS003G008082P07AtanH3 = N3.frac (144193993729085129452186604465068850314791634197199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanH3_exact : hsum (-q11EdgeS003G008082P07AtanDown ^ 2) 3 3 = q11EdgeS003G008082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge8 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (-5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P07AtanH3 = N3.frac (144193993729085129452186604465068850314791634197199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a4467fdc52182e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P07AtanH4 = N3.frac (13250184519240664493954975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb95c368c68097e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5333277391139603090329 : Int) * (13250184519240664493954975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-70666909524894207139741996263309804449383936775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH4) = N3.frac (-70666909524894207139741996263309804449383936775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-70666909524894207139741996263309804449383936775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144193993729085129452186604465068850314791634197199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH4)) = N3.frac (144193993729085129452186604465068850314791634197199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144193993729085129452186604465068850314791634197199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144193993729085129452186604465068850314791634197199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH4)) = q11EdgeS003G008082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P07AtanDown ^ 2) 3 2 q11EdgeS003G008082P07AtanH4 q11EdgeS003G008082P07AtanH3 q11EdgeS003G008082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0985d9dfd3e8419c : q11EdgeS003G008082P07AtanH2 = N3.frac (1220579883057953063265459589194902253401086629249926118484165827008806562413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanH2_exact : hsum (-q11EdgeS003G008082P07AtanDown ^ 2) 2 4 = q11EdgeS003G008082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge8 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (-5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P07AtanH2 = N3.frac (1220579883057953063265459589194902253401086629249926118484165827008806562413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0985d9dfd3e8419c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P07AtanH3 = N3.frac (144193993729085129452186604465068850314791634197199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a4467fdc52182e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5333277391139603090329 : Int) * (144193993729085129452186604465068850314791634197199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-769026566693455427153115763988055613471942256975563898821454097395788471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH3) = N3.frac (-769026566693455427153115763988055613471942256975563898821454097395788471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-769026566693455427153115763988055613471942256975563898821454097395788471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220579883057953063265459589194902253401086629249926118484165827008806562413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH3)) = N3.frac (1220579883057953063265459589194902253401086629249926118484165827008806562413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220579883057953063265459589194902253401086629249926118484165827008806562413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220579883057953063265459589194902253401086629249926118484165827008806562413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH3)) = q11EdgeS003G008082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P07AtanDown ^ 2) 2 3 q11EdgeS003G008082P07AtanH3 q11EdgeS003G008082P07AtanH2 q11EdgeS003G008082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_70252ca14a0a8d84 : q11EdgeS003G008082P07AtanH1 = N3.frac (2460555335394258343427528902689322482078868679975655041488531136668547576720926026561627180396541403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanH1_exact : hsum (-q11EdgeS003G008082P07AtanDown ^ 2) 1 5 = q11EdgeS003G008082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge8 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (-5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P07AtanH1 = N3.frac (2460555335394258343427528902689322482078868679975655041488531136668547576720926026561627180396541403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70252ca14a0a8d84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P07AtanH2 = N3.frac (1220579883057953063265459589194902253401086629249926118484165827008806562413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0985d9dfd3e8419c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5333277391139603090329 : Int) * (1220579883057953063265459589194902253401086629249926118484165827008806562413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6509691094392801738721167936510210287255043346278907800301920366116206555713808714894030015203877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH2) = N3.frac (-6509691094392801738721167936510210287255043346278907800301920366116206555713808714894030015203877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6509691094392801738721167936510210287255043346278907800301920366116206555713808714894030015203877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460555335394258343427528902689322482078868679975655041488531136668547576720926026561627180396541403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH2)) = N3.frac (2460555335394258343427528902689322482078868679975655041488531136668547576720926026561627180396541403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460555335394258343427528902689322482078868679975655041488531136668547576720926026561627180396541403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460555335394258343427528902689322482078868679975655041488531136668547576720926026561627180396541403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH2)) = q11EdgeS003G008082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P07AtanDown ^ 2) 1 4 q11EdgeS003G008082P07AtanH2 q11EdgeS003G008082P07AtanH1 q11EdgeS003G008082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1fe3f28ed740ae96 : q11EdgeS003G008082P07AtanH0 = N3.frac (8934373003431232141934798230108378666640783943405997829707015949952072246781731318406190351912587023353639051365047867156253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanH0_exact : hsum (-q11EdgeS003G008082P07AtanDown ^ 2) 0 6 = q11EdgeS003G008082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge8 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (-5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P07AtanH0 = N3.frac (8934373003431232141934798230108378666640783943405997829707015949952072246781731318406190351912587023353639051365047867156253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1fe3f28ed740ae96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P07AtanH1 = N3.frac (2460555335394258343427528902689322482078868679975655041488531136668547576720926026561627180396541403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70252ca14a0a8d84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5333277391139603090329 : Int) * (2460555335394258343427528902689322482078868679975655041488531136668547576720926026561627180396541403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13122824139906121222961700882057477911646628747261642251218720461271763506623420985530797203090562571765439520522197391587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH1) = N3.frac (-13122824139906121222961700882057477911646628747261642251218720461271763506623420985530797203090562571765439520522197391587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13122824139906121222961700882057477911646628747261642251218720461271763506623420985530797203090562571765439520522197391587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934373003431232141934798230108378666640783943405997829707015949952072246781731318406190351912587023353639051365047867156253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH1)) = N3.frac (8934373003431232141934798230108378666640783943405997829707015949952072246781731318406190351912587023353639051365047867156253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934373003431232141934798230108378666640783943405997829707015949952072246781731318406190351912587023353639051365047867156253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934373003431232141934798230108378666640783943405997829707015949952072246781731318406190351912587023353639051365047867156253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P07AtanDown ^ 2)) * q11EdgeS003G008082P07AtanH1)) = q11EdgeS003G008082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P07AtanDown ^ 2) 0 5 q11EdgeS003G008082P07AtanH1 q11EdgeS003G008082P07AtanH0 q11EdgeS003G008082P07AtanH1_exact hBridge33
theorem q11EdgeS003G008082P07AtanP0_exact : (q11EdgeS003G008082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ffdf9b0bb3e1bc9 : q11EdgeS003G008082P07AtanP1 = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanP1_exact : (q11EdgeS003G008082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G008082P07AtanP1 = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ffdf9b0bb3e1bc9
  have hBridge2 : q11EdgeS003G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge10 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5333277391139603090329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P07AtanP0 * (q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5333277391139603090329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5333277391139603090329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P07AtanP0 * (q11EdgeS003G008082P07AtanDown ^ 2)) = q11EdgeS003G008082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07AtanDown ^ 2) 0 q11EdgeS003G008082P07AtanP0 q11EdgeS003G008082P07AtanP1 q11EdgeS003G008082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_28fc3d4d69e9bd1e : q11EdgeS003G008082P07AtanP2 = N3.frac (28443847730840850891750261926107406933328241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanP2_exact : (q11EdgeS003G008082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G008082P07AtanP2 = N3.frac (28443847730840850891750261926107406933328241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28fc3d4d69e9bd1e
  have hBridge2 : q11EdgeS003G008082P07AtanP1 = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ffdf9b0bb3e1bc9
  have hBridge3 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge10 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5333277391139603090329 : Int) * (5333277391139603090329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (28443847730840850891750261926107406933328241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P07AtanP1 * (q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (28443847730840850891750261926107406933328241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28443847730840850891750261926107406933328241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (28443847730840850891750261926107406933328241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P07AtanP1 * (q11EdgeS003G008082P07AtanDown ^ 2)) = q11EdgeS003G008082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07AtanDown ^ 2) 1 q11EdgeS003G008082P07AtanP1 q11EdgeS003G008082P07AtanP2 q11EdgeS003G008082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ddc017cad5be540e : q11EdgeS003G008082P07AtanP3 = N3.frac (151698930019911012524246757335000978051735933960568614308929681289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanP3_exact : (q11EdgeS003G008082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G008082P07AtanP3 = N3.frac (151698930019911012524246757335000978051735933960568614308929681289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddc017cad5be540e
  have hBridge2 : q11EdgeS003G008082P07AtanP2 = N3.frac (28443847730840850891750261926107406933328241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28fc3d4d69e9bd1e
  have hBridge3 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge10 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28443847730840850891750261926107406933328241 : Int) * (5333277391139603090329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (151698930019911012524246757335000978051735933960568614308929681289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P07AtanP2 * (q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (151698930019911012524246757335000978051735933960568614308929681289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151698930019911012524246757335000978051735933960568614308929681289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (151698930019911012524246757335000978051735933960568614308929681289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P07AtanP2 * (q11EdgeS003G008082P07AtanDown ^ 2)) = q11EdgeS003G008082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07AtanDown ^ 2) 2 q11EdgeS003G008082P07AtanP2 q11EdgeS003G008082P07AtanP3 q11EdgeS003G008082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4c4fa02809a7e9c2 : q11EdgeS003G008082P07AtanP4 = N3.frac (809052473735260222357865357049788399573133969746429514221966197615031309207297448154081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanP4_exact : (q11EdgeS003G008082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G008082P07AtanP4 = N3.frac (809052473735260222357865357049788399573133969746429514221966197615031309207297448154081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c4fa02809a7e9c2
  have hBridge2 : q11EdgeS003G008082P07AtanP3 = N3.frac (151698930019911012524246757335000978051735933960568614308929681289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddc017cad5be540e
  have hBridge3 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge10 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151698930019911012524246757335000978051735933960568614308929681289 : Int) * (5333277391139603090329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (809052473735260222357865357049788399573133969746429514221966197615031309207297448154081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P07AtanP3 * (q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (809052473735260222357865357049788399573133969746429514221966197615031309207297448154081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (809052473735260222357865357049788399573133969746429514221966197615031309207297448154081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (809052473735260222357865357049788399573133969746429514221966197615031309207297448154081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P07AtanP3 * (q11EdgeS003G008082P07AtanDown ^ 2)) = q11EdgeS003G008082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07AtanDown ^ 2) 3 q11EdgeS003G008082P07AtanP3 q11EdgeS003G008082P07AtanP4 q11EdgeS003G008082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_589085105da95aca : q11EdgeS003G008082P07AtanP5 = N3.frac (4314901266417830888974600452629924635581310898758655097795254430005645340394045492679584356723296364152982649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanP5_exact : (q11EdgeS003G008082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G008082P07AtanP5 = N3.frac (4314901266417830888974600452629924635581310898758655097795254430005645340394045492679584356723296364152982649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_589085105da95aca
  have hBridge2 : q11EdgeS003G008082P07AtanP4 = N3.frac (809052473735260222357865357049788399573133969746429514221966197615031309207297448154081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c4fa02809a7e9c2
  have hBridge3 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge10 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (809052473735260222357865357049788399573133969746429514221966197615031309207297448154081 : Int) * (5333277391139603090329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4314901266417830888974600452629924635581310898758655097795254430005645340394045492679584356723296364152982649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P07AtanP4 * (q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (4314901266417830888974600452629924635581310898758655097795254430005645340394045492679584356723296364152982649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4314901266417830888974600452629924635581310898758655097795254430005645340394045492679584356723296364152982649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4314901266417830888974600452629924635581310898758655097795254430005645340394045492679584356723296364152982649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P07AtanP4 * (q11EdgeS003G008082P07AtanDown ^ 2)) = q11EdgeS003G008082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07AtanDown ^ 2) 4 q11EdgeS003G008082P07AtanP4 q11EdgeS003G008082P07AtanP5 q11EdgeS003G008082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a888fca80bc927e2 : q11EdgeS003G008082P07AtanP6 = N3.frac (23012565369185858590686112707119311066154899213000945351461961100229767529227677371568451142357918665135422927910474873323116701521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanP6_exact : (q11EdgeS003G008082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G008082P07AtanP6 = N3.frac (23012565369185858590686112707119311066154899213000945351461961100229767529227677371568451142357918665135422927910474873323116701521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a888fca80bc927e2
  have hBridge2 : q11EdgeS003G008082P07AtanP5 = N3.frac (4314901266417830888974600452629924635581310898758655097795254430005645340394045492679584356723296364152982649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_589085105da95aca
  have hBridge3 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73029291323 : Int) * (-73029291323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5333277391139603090329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P07AtanDown ^ 2) = (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanDown) := pow_two q11EdgeS003G008082P07AtanDown
  have hBridge10 : (q11EdgeS003G008082P07AtanDown ^ 2) = N3.frac (5333277391139603090329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4314901266417830888974600452629924635581310898758655097795254430005645340394045492679584356723296364152982649 : Int) * (5333277391139603090329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23012565369185858590686112707119311066154899213000945351461961100229767529227677371568451142357918665135422927910474873323116701521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P07AtanP5 * (q11EdgeS003G008082P07AtanDown ^ 2)) = N3.frac (23012565369185858590686112707119311066154899213000945351461961100229767529227677371568451142357918665135422927910474873323116701521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23012565369185858590686112707119311066154899213000945351461961100229767529227677371568451142357918665135422927910474873323116701521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23012565369185858590686112707119311066154899213000945351461961100229767529227677371568451142357918665135422927910474873323116701521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P07AtanP5 * (q11EdgeS003G008082P07AtanDown ^ 2)) = q11EdgeS003G008082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P07AtanDown ^ 2) 5 q11EdgeS003G008082P07AtanP5 q11EdgeS003G008082P07AtanP6 q11EdgeS003G008082P07AtanP5_exact hBridge19
def q11EdgeS003G008082P07AtanSeries : QI := ⟨((-10254256381744298367960160219724601554230112701525016752813493336768508475083981316139086763261762231218794195308525383835689409426207409441007606171180780033667 : Rat) / (45045 * 2 ^ 520)), ((-10254256381603667558013187129186075053902587908588147442339999426528250425852661135061015180163045059719861335207920768172721801227140448181637874831211757234557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G008082P07AtanShifted : QI := ⟨((2634285351901057946372931017033663688015744328567549925053577616299636657007966040838160974122823931356328389516806929884297754331238416948234909717971535437203668756879847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2634285351914469545556604675513269345110593391909786507613677754328278666876348855970024031812000928385327103879351927680539507007791782322766835996030184406820310479022379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G008082P07AtanPositive : QI := ⟨((20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G008082P07AtanValue : QI := ⟨((1530674120593 : Rat) / 1099511627776), ((1530674120595 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_81d49706f21d7c22 : q11EdgeS003G008082P07AtanSeries.lo = N3.frac (-10254256381744298367960160219724601554230112701525016752813493336768508475083981316139086763261762231218794195308525383835689409426207409441007606171180780033667) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_498fb849a5119947 : q11EdgeS003G008082P07AtanSeries.hi = N3.frac (-10254256381603667558013187129186075053902587908588147442339999426528250425852661135061015180163045059719861335207920768172721801227140448181637874831211757234557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanSeries_exact : atser q11EdgeS003G008082P07AtanRatio = q11EdgeS003G008082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082P07AtanRatio q11EdgeS003G008082P07AtanDown q11EdgeS003G008082P07AtanUp q11EdgeS003G008082P07AtanH0 q11EdgeS003G008082P07AtanP6 q11EdgeS003G008082P07AtanSeries
    q11EdgeS003G008082P07AtanDown_exact q11EdgeS003G008082P07AtanUp_exact q11EdgeS003G008082P07AtanH0_exact q11EdgeS003G008082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P07AtanDown = N3.frac (-73029291323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P07AtanUp = N3.frac (-36514645661) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G008082P07AtanH0 = N3.frac (8934373003431232141934798230108378666640783943405997829707015949952072246781731318406190351912587023353639051365047867156253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1fe3f28ed740ae96
  have hBridge7 : q11EdgeS003G008082P07AtanP6 = N3.frac (23012565369185858590686112707119311066154899213000945351461961100229767529227677371568451142357918665135422927910474873323116701521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a888fca80bc927e2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-73029291323 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73029291322 rfl
  have hBridge11 : q11EdgeS003G008082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-73029291323 : Int) * (8934373003431232141934798230108378666640783943405997829707015949952072246781731318406190351912587023353639051365047867156253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-652470928855925930690197664817809575509308112396097360371179411546057471997766205646198547256416207959082310734327441510393803898092719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanH0) = N3.frac (-652470928855925930690197664817809575509308112396097360371179411546057471997766205646198547256416207959082310734327441510393803898092719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G008082P07AtanDown) = N3.frac (73029291323) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-73029291323) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (73029291323 : Int) * (23012565369185858590686112707119311066154899213000945351461961100229767529227677371568451142357918665135422927910474873323116701521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1680591340435855114351098339338628343969283860069949467146318181141573295128533967962927335911148587332114084249187697187185410705703946202283 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G008082P07AtanDown) * q11EdgeS003G008082P07AtanP6) = N3.frac (1680591340435855114351098339338628343969283860069949467146318181141573295128533967962927335911148587332114084249187697187185410705703946202283) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1680591340435855114351098339338628343969283860069949467146318181141573295128533967962927335911148587332114084249187697187185410705703946202283 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1680591340435855114351098339338628343969283860069949467146318181141573295128533967962927335911148587332114084249187697187185410705703946202283 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G008082P07AtanDown) * q11EdgeS003G008082P07AtanP6) / (13 : Rat)) = N3.frac (1680591340435855114351098339338628343969283860069949467146318181141573295128533967962927335911148587332114084249187697187185410705703946202283) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-652470928855925930690197664817809575509308112396097360371179411546057471997766205646198547256416207959082310734327441510393803898092719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1680591340435855114351098339338628343969283860069949467146318181141573295128533967962927335911148587332114084249187697187185410705703946202283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10254256381744298367960160219724601554230112701525016752813493336768508475083981316139086763261762231218794195308525383835689409426207409441007606171180780033667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanH0) - (((-q11EdgeS003G008082P07AtanDown) * q11EdgeS003G008082P07AtanP6) / (13 : Rat))) = N3.frac (-10254256381744298367960160219724601554230112701525016752813493336768508475083981316139086763261762231218794195308525383835689409426207409441007606171180780033667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-652470928855925930690197664817809575509308112396097360371179411546057471997766205646198547256416207959082310734327441510393803898092719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1680591340435855114351098339338628343969283860069949467146318181141573295128533967962927335911148587332114084249187697187185410705703946202283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10254256381744286721462170999248659101118621084830593045676343052018701151098986005036151522521364248132356331048815172285085562555465902246111415642833598212477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanH0) + (((-q11EdgeS003G008082P07AtanDown) * q11EdgeS003G008082P07AtanP6) / (13 : Rat))) = N3.frac (-10254256381744286721462170999248659101118621084830593045676343052018701151098986005036151522521364248132356331048815172285085562555465902246111415642833598212477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36514645661 : Int) * 1099511627776 - (-73029291323 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G008082P07AtanUp - q11EdgeS003G008082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10254256381744286721462170999248659101118621084830593045676343052018701151098986005036151522521364248132356331048815172285085562555465902246111415642833598212477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10254256381603667558013187129186075053902587908588147442339999426528250425852661135061015180163045059719861335207920768172721801227140448181637874831211757234557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanH0) + (((-q11EdgeS003G008082P07AtanDown) * q11EdgeS003G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P07AtanUp - q11EdgeS003G008082P07AtanDown)) = N3.frac (-10254256381603667558013187129186075053902587908588147442339999426528250425852661135061015180163045059719861335207920768172721801227140448181637874831211757234557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G008082P07AtanSeries.lo = N3.frac (-10254256381744298367960160219724601554230112701525016752813493336768508475083981316139086763261762231218794195308525383835689409426207409441007606171180780033667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81d49706f21d7c22
  have hBridge53 : q11EdgeS003G008082P07AtanSeries.hi = N3.frac (-10254256381603667558013187129186075053902587908588147442339999426528250425852661135061015180163045059719861335207920768172721801227140448181637874831211757234557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_498fb849a5119947
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10254256381744298367960160219724601554230112701525016752813493336768508475083981316139086763261762231218794195308525383835689409426207409441007606171180780033667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10254256381744298367960160219724601554230112701525016752813493336768508475083981316139086763261762231218794195308525383835689409426207409441007606171180780033667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanH0) - (((-q11EdgeS003G008082P07AtanDown) * q11EdgeS003G008082P07AtanP6) / (13 : Rat))) = q11EdgeS003G008082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10254256381603667558013187129186075053902587908588147442339999426528250425852661135061015180163045059719861335207920768172721801227140448181637874831211757234557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10254256381603667558013187129186075053902587908588147442339999426528250425852661135061015180163045059719861335207920768172721801227140448181637874831211757234557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G008082P07AtanDown * q11EdgeS003G008082P07AtanH0) + (((-q11EdgeS003G008082P07AtanDown) * q11EdgeS003G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P07AtanUp - q11EdgeS003G008082P07AtanDown)) = q11EdgeS003G008082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6b338905c8bf3485 : q11EdgeS003G008082P07AtanShifted.lo = N3.frac (2634285351901057946372931017033663688015744328567549925053577616299636657007966040838160974122823931356328389516806929884297754331238416948234909717971535437203668756879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7133ccc09a0db8a : q11EdgeS003G008082P07AtanShifted.hi = N3.frac (2634285351914469545556604675513269345110593391909786507613677754328278666876348855970024031812000928385327103879351927680539507007791782322766835996030184406820310479022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanShifted_exact : atanS q11EdgeS003G008082P07AtanReduced = q11EdgeS003G008082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082P07AtanReduced q11EdgeS003G008082P07AtanRatio q11EdgeS003G008082P07AtanIndex q11EdgeS003G008082P07AtanSeries q11EdgeS003G008082P07AtanShifted
    q11EdgeS003G008082P07AtanIndex_exact q11EdgeS003G008082P07AtanRatio_exact q11EdgeS003G008082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G008082P07AtanSeries.lo = N3.frac (-10254256381744298367960160219724601554230112701525016752813493336768508475083981316139086763261762231218794195308525383835689409426207409441007606171180780033667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81d49706f21d7c22
  have hBridge9 : q11EdgeS003G008082P07AtanSeries.hi = N3.frac (-10254256381603667558013187129186075053902587908588147442339999426528250425852661135061015180163045059719861335207920768172721801227140448181637874831211757234557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_498fb849a5119947
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10254256381744298367960160219724601554230112701525016752813493336768508475083981316139086763261762231218794195308525383835689409426207409441007606171180780033667 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2634285351901057946372931017033663688015744328567549925053577616299636657007966040838160974122823931356328389516806929884297754331238416948234909717971535437203668756879847149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G008082P07AtanSeries.lo) = N3.frac (2634285351901057946372931017033663688015744328567549925053577616299636657007966040838160974122823931356328389516806929884297754331238416948234909717971535437203668756879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10254256381603667558013187129186075053902587908588147442339999426528250425852661135061015180163045059719861335207920768172721801227140448181637874831211757234557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2634285351914469545556604675513269345110593391909786507613677754328278666876348855970024031812000928385327103879351927680539507007791782322766835996030184406820310479022379283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G008082P07AtanSeries.hi) = N3.frac (2634285351914469545556604675513269345110593391909786507613677754328278666876348855970024031812000928385327103879351927680539507007791782322766835996030184406820310479022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G008082P07AtanShifted.lo = N3.frac (2634285351901057946372931017033663688015744328567549925053577616299636657007966040838160974122823931356328389516806929884297754331238416948234909717971535437203668756879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b338905c8bf3485
  have hBridge21 : q11EdgeS003G008082P07AtanShifted.hi = N3.frac (2634285351914469545556604675513269345110593391909786507613677754328278666876348855970024031812000928385327103879351927680539507007791782322766835996030184406820310479022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7133ccc09a0db8a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2634285351901057946372931017033663688015744328567549925053577616299636657007966040838160974122823931356328389516806929884297754331238416948234909717971535437203668756879847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2634285351901057946372931017033663688015744328567549925053577616299636657007966040838160974122823931356328389516806929884297754331238416948234909717971535437203668756879847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G008082P07AtanSeries.lo) = q11EdgeS003G008082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2634285351914469545556604675513269345110593391909786507613677754328278666876348855970024031812000928385327103879351927680539507007791782322766835996030184406820310479022379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2634285351914469545556604675513269345110593391909786507613677754328278666876348855970024031812000928385327103879351927680539507007791782322766835996030184406820310479022379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G008082P07AtanSeries.hi) = q11EdgeS003G008082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G008082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f6ffa18f0fbf1412 : q11EdgeS003G008082P07AtanPositive.lo = N3.frac (20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fde48756d70d3789 : q11EdgeS003G008082P07AtanPositive.hi = N3.frac (20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P07AtanPositive_exact : atanP q11EdgeS003G008082P07AtanMagnitude = q11EdgeS003G008082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082P07AtanMagnitude q11EdgeS003G008082P07AtanReduced q11EdgeS003G008082P07AtanShifted q11EdgeS003G008082P07AtanPositive
    q11EdgeS003G008082P07AtanReduced_exact q11EdgeS003G008082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P07AtanMagnitude = N3.frac (3171594171970883) (572731862500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (572731862500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572731862499999 rfl
  have hInt7 : (1 : Int) * 572731862500000 < (3171594171970883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2598862309470882 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082P07AtanShifted.lo = N3.frac (2634285351901057946372931017033663688015744328567549925053577616299636657007966040838160974122823931356328389516806929884297754331238416948234909717971535437203668756879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b338905c8bf3485
  have hBridge24 : q11EdgeS003G008082P07AtanShifted.hi = N3.frac (2634285351914469545556604675513269345110593391909786507613677754328278666876348855970024031812000928385327103879351927680539507007791782322766835996030184406820310479022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7133ccc09a0db8a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2634285351914469545556604675513269345110593391909786507613677754328278666876348855970024031812000928385327103879351927680539507007791782322766835996030184406820310479022379283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P07AtanShifted.hi) = N3.frac (20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2634285351901057946372931017033663688015744328567549925053577616299636657007966040838160974122823931356328389516806929884297754331238416948234909717971535437203668756879847149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P07AtanShifted.lo) = N3.frac (20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082P07AtanPositive.lo = N3.frac (20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6ffa18f0fbf1412
  have hBridge46 : q11EdgeS003G008082P07AtanPositive.hi = N3.frac (20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde48756d70d3789
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P07AtanShifted.hi) = q11EdgeS003G008082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P07AtanShifted.lo) = q11EdgeS003G008082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082P07AtanValue_exact : atanI q11EdgeS003G008082P07AtanArgument = q11EdgeS003G008082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082P07AtanArgument q11EdgeS003G008082P07AtanMagnitude q11EdgeS003G008082P07AtanPositive q11EdgeS003G008082P07AtanValue
    q11EdgeS003G008082P07AtanMagnitude_exact q11EdgeS003G008082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P07AtanArgument = N3.frac (3171594171970883) (572731862500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (572731862500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572731862499999 rfl
  have hInt7 : (0 : Int) * 572731862500000 ≤ (3171594171970883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3171594171970883 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P07AtanPositive.lo = N3.frac (20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6ffa18f0fbf1412
  have hBridge10 : q11EdgeS003G008082P07AtanPositive.hi = N3.frac (20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde48756d70d3789
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1530674120593 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14109426731462545266545988282876911824749410113834720940574594281142254964433463745950300045309305257630804401581480042725433879409192536570419211116823772872957197164899991552 rfl
  have hInt13 : (20527087626546027384416363952352129111818839422022140050274104572344338487308352796638581915887886423101349722118501166729689708451940313084336935982584759736664609253123632877 : Int) * 1099511627776 < ((1530674120593 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 635561261805625786928424706483008556410453982566264403652891686446779721471392786521390085572730018255364667071114297135585252701748216438299141409520419127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G008082P07AtanPositive.lo) = N3.frac (1530674120593) 1099511627776 := root129_rdn_cert (1530674120593 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1530674120595 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14110648068776100001635209049932851135527043013699054387345498189924478768188731385365071422965637368137661530048262931271589827910692477418691472165613914013317128443444330495 rfl
  have hInt17 : (20527087626559438983673762550798075624181060550311176234740004030854985423897873041608390147006587702792706887135456340905362306471756650158173957921198112471324842737897885971 : Int) * 1099511627776 ≤ (1530674120595 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 634339924492071051839203939427069245632821082701930956881987777664555917716125147106618707916397907748507538604331408589429304200248275590026880360730277986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G008082P07AtanPositive.hi) = N3.frac (1530674120595) 1099511627776 := root129_rup_cert (1530674120595 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082P07AtanValue.lo = N3.frac (1530674120593) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082P07AtanValue.hi = N3.frac (1530674120595) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1530674120593 : Int) * 1099511627776 = (1530674120593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082P07AtanPositive.lo) = q11EdgeS003G008082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1530674120595 : Int) * 1099511627776 = (1530674120595 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082P07AtanPositive.hi) = q11EdgeS003G008082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082P07 : EV := ⟨⟨((-696848465559 : Rat) / 1099511627776), ((-696848465555 : Rat) / 1099511627776)⟩, ⟨((536627509691 : Rat) / 2199023255552), ((268313754847 : Rat) / 1099511627776)⟩, ⟨((1530674120593 : Rat) / 1099511627776), ((1530674120595 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G008082P07AtU_exact : edge q11EdgeS003G008082P07U q11EdgeS003G008082Y = q11EdgeS003G008082P07 := by
  refine q11Edge082_exact q11EdgeS003G008082P07U q11EdgeS003G008082Y q11EdgeS003G008082P07LogArgument q11EdgeS003G008082P07AtanArgument q11EdgeS003G008082P07LogValue q11EdgeS003G008082P07AtanValue q11EdgeS003G008082P07
    q11EdgeS003G008082P07LogArgument_exact q11EdgeS003G008082P07AtanArgument_exact q11EdgeS003G008082P07LogValue_exact q11EdgeS003G008082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P07U = N3.frac (3171594171970883) (2525020254100625) := rfl
  have hBridge5 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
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
  have hInt17 : 0 < (2525020254100625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2525020254100624 rfl
  have hInt18 : (0 : Int) * 2525020254100625 ≤ (3171594171970883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3171594171970883 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082P07LogValue.lo = N3.frac (536627509691) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G008082P07LogValue.hi = N3.frac (268313754847) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (536627509691 : Int) * (2199023255552 : Int) = (536627509691 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.lo) = N3.frac (536627509691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (268313754847 : Int) * (1099511627776 : Int) = (268313754847 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.hi) = N3.frac (268313754847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082P07AtanValue.lo = N3.frac (1530674120593) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082P07AtanValue.hi = N3.frac (1530674120595) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((536627509691 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1662395745861 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1662395745861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2525020254100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3171594171970883 : Int) * (-1662395745861 : Int) * (5552578259507094665297920000 : Int) = (-5272444659081936745159765263 : Int) * 2525020254100625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.lo) - (1 : Rat))) = N3.frac (-5272444659081936745159765263) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1530674120593 : Int) * (138814456487677366632448 : Int) = (43833291998388924723125 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082P07AtanValue.lo) = N3.frac (43833291998388924723125) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5272444659081936745159765263 : Int) * 138814456487677366632448 + (43833291998388924723125 : Int) * 5552578259507094665297920000) * (5552578259507094665297920000 : Int) = (-3519112979146379756234765263 : Int) * 5552578259507094665297920000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P07AtanValue.lo)) = N3.frac (-3519112979146379756234765263) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((268313754847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-831197872929 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.hi) - (1 : Rat)) = N3.frac (-831197872929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2525020254100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2776289129753547332648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3171594171970883 : Int) * (-831197872929 : Int) * (2776289129753547332648960000 : Int) = (-2636222329536210981321926307 : Int) * 2525020254100625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.hi) - (1 : Rat))) = N3.frac (-2636222329536210981321926307) (2776289129753547332648960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (1530674120595 : Int) * (138814456487677366632448 : Int) = (43833291998446197909375 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082P07AtanValue.hi) = N3.frac (43833291998446197909375) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2776289129753547332648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2776289129753547332648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2636222329536210981321926307 : Int) * 138814456487677366632448 + (43833291998446197909375 : Int) * 2776289129753547332648960000) * (2776289129753547332648960000 : Int) = (-1759556489567287023134426307 : Int) * 2776289129753547332648960000 * 138814456487677366632448 := rfl
  have hBridge77 : ((q11EdgeS003G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P07AtanValue.hi)) = N3.frac (-1759556489567287023134426307) (2776289129753547332648960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5552578259507094665297920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-696848465559 : Int) * 5552578259507094665297920000 ≤ (-3519112979146379756234765263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4897072431869398471946534912 rfl
  have hInt80 : (-3519112979146379756234765263 : Int) * 1099511627776 < ((-696848465559 : Int)+1) * 5552578259507094665297920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 655505827637696193351385087 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P07AtanValue.lo))) = N3.frac (-696848465559) 1099511627776 := root129_rdn_cert (-696848465559 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2776289129753547332648960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-696848465555 : Int)-1) * 2776289129753547332648960000 < (-1759556489567287023134426307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 609926517510038325735456767 rfl
  have hInt84 : (-1759556489567287023134426307 : Int) * 1099511627776 ≤ (-696848465555 : Int) * 2776289129753547332648960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2166362612243509006913503232 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P07AtanValue.hi))) = N3.frac (-696848465555) 1099511627776 := root129_rup_cert (-696848465555 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082P07.g.lo = N3.frac (-696848465559) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-696848465559 : Int) * 1099511627776 = (-696848465559 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P07AtanValue.lo))) = q11EdgeS003G008082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082P07.g.hi = N3.frac (-696848465555) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-696848465555 : Int) * 1099511627776 = (-696848465555 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P07AtanValue.hi))) = q11EdgeS003G008082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082P07.l.lo = N3.frac (536627509691) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (536627509691 : Int) * 2199023255552 = (536627509691 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.lo) = q11EdgeS003G008082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082P07.l.hi = N3.frac (268313754847) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (268313754847 : Int) * 1099511627776 = (268313754847 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P07LogValue.hi) = q11EdgeS003G008082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082P07.a.lo = N3.frac (1530674120593) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1530674120593 : Int) * 1099511627776 = (1530674120593 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082P07AtanValue.lo = q11EdgeS003G008082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082P07.a.hi = N3.frac (1530674120595) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1530674120595 : Int) * 1099511627776 = (1530674120595 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G008082P07AtanValue.hi = q11EdgeS003G008082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082P07_exact : edge (q11EdgeS003G008082X - pinnedEdge 7) q11EdgeS003G008082Y = q11EdgeS003G008082P07 := by
  rw [q11EdgeS003G008082P07U_exact]
  exact q11EdgeS003G008082P07AtU_exact

end Li2Lean.P0.Q11Data
end
