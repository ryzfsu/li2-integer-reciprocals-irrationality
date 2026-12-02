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
def q11EdgeS003G008082P08U : Rat := ((22847733121666439 : Rat) / 20200162032805000)
def q11EdgeS003G008082P08LogArgument : Rat := ((543012303123547651468296378940721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082P08AtanArgument : Rat := ((3263961874523777 : Rat) / 654550700000000)
theorem q11EdgeS003G008082P08U_exact : q11EdgeS003G008082X - pinnedEdge 8 = q11EdgeS003G008082P08U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 32 - (40 : Int) * 20200162032805000) * (20200162032805000 : Int) = (22847733121666439 : Int) * 20200162032805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G008082X - pinnedEdge 8) = N3.frac (22847733121666439) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082P08U = N3.frac (22847733121666439) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22847733121666439 : Int) * 20200162032805000 = (22847733121666439 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X - pinnedEdge 8) = q11EdgeS003G008082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082P08LogArgument_exact : q11EdgeS003G008082P08U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082P08LogArgument := by
  have hBridge1 : q11EdgeS003G008082P08U = N3.frac (22847733121666439) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22847733121666439 : Int) * (22847733121666439 : Int) * (408046546151576629896168025000000 : Int) = (522018908798893641468296378940721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082P08U * q11EdgeS003G008082P08U) = N3.frac (522018908798893641468296378940721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08U ^ 2) = (q11EdgeS003G008082P08U * q11EdgeS003G008082P08U) := pow_two q11EdgeS003G008082P08U
  have hBridge8 : (q11EdgeS003G008082P08U ^ 2) = N3.frac (522018908798893641468296378940721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt10 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916370980000 : Int) * (916370980000 : Int) * (16321861846063065195846721 : Int) = (839735772986160400000000 : Int) * 4040032406561 * 4040032406561 := rfl
  have hBridge14 : (q11EdgeS003G008082Y * q11EdgeS003G008082Y) = N3.frac (839735772986160400000000) (16321861846063065195846721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G008082Y ^ 2) = (q11EdgeS003G008082Y * q11EdgeS003G008082Y) := pow_two q11EdgeS003G008082Y
  have hBridge16 : (q11EdgeS003G008082Y ^ 2) = N3.frac (839735772986160400000000) (16321861846063065195846721) := hBridge15.trans hBridge14
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((522018908798893641468296378940721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (543012303123547651468296378940721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082P08U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (543012303123547651468296378940721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082P08LogArgument = N3.frac (543012303123547651468296378940721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (543012303123547651468296378940721 : Int) * 408046546151576629896168025000000 = (543012303123547651468296378940721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082P08U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082P08AtanArgument_exact : q11EdgeS003G008082P08U / q11EdgeS003G008082Y = q11EdgeS003G008082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G008082P08U = N3.frac (22847733121666439) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22847733121666439 : Int) * 4040032406561 * (654550700000000 : Int) = (3263961874523777 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082P08U / q11EdgeS003G008082Y) = N3.frac (3263961874523777) (654550700000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082P08AtanArgument = N3.frac (3263961874523777) (654550700000000) := rfl
  have hInt10 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3263961874523777 : Int) * 654550700000000 = (3263961874523777 : Int) * 654550700000000 := rfl
  have hBridge13 : (q11EdgeS003G008082P08U / q11EdgeS003G008082Y) = q11EdgeS003G008082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082P08LogK : Int := 0
def q11EdgeS003G008082P08LogDown : Rat := ((1463186851943 : Rat) / 1099511627776)
def q11EdgeS003G008082P08LogUp : Rat := ((182898356493 : Rat) / 137438953472)
def q11EdgeS003G008082P08LogY : Rat := ((363675224167 : Rat) / 2562698479719)
theorem q11EdgeS003G008082P08LogK_exact : logRed q11EdgeS003G008082P08LogArgument = q11EdgeS003G008082P08LogK := by
  have hBridge1 : q11EdgeS003G008082P08LogArgument = N3.frac (543012303123547651468296378940721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-176468334048775209947280736710319 : Int) * 543012303123547651468296378940721 + (234837121901787081419485720309578 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082P08LogArgument.num = (543012303123547651468296378940721 : Int) ∧ q11EdgeS003G008082P08LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (-176468334048775209947280736710319) (234837121901787081419485720309578) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 543012303123547651468296378940721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (543012303123547651468296378940721 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 543012303123547651468296378940721 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 408046546151576629896168025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (408046546151576629896168025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 408046546151576629896168025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (543012303123547651468296378940721 : Int) * 1 * (408046546151576629896168025000000 : Int) = (543012303123547651468296378940721 : Int) * 408046546151576629896168025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082P08LogArgument / pow2z (0 : Int)) = N3.frac (543012303123547651468296378940721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (543012303123547651468296378940721 : Int) * 3 ≤ (4 : Int) * 408046546151576629896168025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3149275235663565179782963177837 rfl
  have hBridge42 : (q11EdgeS003G008082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt45 : (2 : Int) * 408046546151576629896168025000000 ≤ (543012303123547651468296378940721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 812943817067489694612553086822163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (108 : Int) - 108 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G008082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 543012303123547651468296378940721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G008082P08LogDown_exact : rdn (q11EdgeS003G008082P08LogArgument / pow2z q11EdgeS003G008082P08LogK) = q11EdgeS003G008082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P08LogArgument = N3.frac (543012303123547651468296378940721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (543012303123547651468296378940721 : Int) * 1 * (408046546151576629896168025000000 : Int) = (543012303123547651468296378940721 : Int) * 408046546151576629896168025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P08LogArgument / pow2z q11EdgeS003G008082P08LogK) = N3.frac (543012303123547651468296378940721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (408046546151576629896168025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1463186851943 : Int) * 408046546151576629896168025000000 ≤ (543012303123547651468296378940721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27136697905156607992950746066496 rfl
  have hInt18 : (543012303123547651468296378940721 : Int) * 1099511627776 < ((1463186851943 : Int)+1) * 408046546151576629896168025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380909848246420021903217278933503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082P08LogArgument / pow2z q11EdgeS003G008082P08LogK)) = N3.frac (1463186851943) 1099511627776 := root129_rdn_cert (1463186851943 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P08LogDown = N3.frac (1463186851943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463186851943 : Int) * 1099511627776 = (1463186851943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082P08LogArgument / pow2z q11EdgeS003G008082P08LogK)) = q11EdgeS003G008082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P08LogUp_exact : rup (q11EdgeS003G008082P08LogArgument / pow2z q11EdgeS003G008082P08LogK) = q11EdgeS003G008082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P08LogArgument = N3.frac (543012303123547651468296378940721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (543012303123547651468296378940721 : Int) * 1 * (408046546151576629896168025000000 : Int) = (543012303123547651468296378940721 : Int) * 408046546151576629896168025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P08LogArgument / pow2z q11EdgeS003G008082P08LogK) = N3.frac (543012303123547651468296378940721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (408046546151576629896168025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1463186851944 : Int)-1) * 408046546151576629896168025000000 < (543012303123547651468296378940721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27136697905156607992950746066495 rfl
  have hInt18 : (543012303123547651468296378940721 : Int) * 1099511627776 ≤ (1463186851944 : Int) * 408046546151576629896168025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380909848246420021903217278933504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082P08LogArgument / pow2z q11EdgeS003G008082P08LogK)) = N3.frac (1463186851944) 1099511627776 := root129_rup_cert (1463186851944 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P08LogUp = N3.frac (182898356493) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463186851944 : Int) * 137438953472 = (182898356493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082P08LogArgument / pow2z q11EdgeS003G008082P08LogK)) = q11EdgeS003G008082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P08LogY_exact : logCoordinate q11EdgeS003G008082P08LogDown = q11EdgeS003G008082P08LogY := by
  have hBridge1 : q11EdgeS003G008082P08LogDown = N3.frac (1463186851943) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1463186851943 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (363675224167 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082P08LogDown - (1 : Rat)) = N3.frac (363675224167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1463186851943 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2562698479719 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082P08LogDown + (1 : Rat)) = N3.frac (2562698479719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363675224167 : Int) * 1099511627776 * (2562698479719 : Int) = (363675224167 : Int) * 1099511627776 * (2562698479719 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082P08LogDown - (1 : Rat)) / (q11EdgeS003G008082P08LogDown + (1 : Rat))) = N3.frac (363675224167) (2562698479719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082P08LogDown = ((q11EdgeS003G008082P08LogDown - (1 : Rat)) / (q11EdgeS003G008082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082P08LogDown = N3.frac (363675224167) (2562698479719) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt23 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (363675224167 : Int) * 2562698479719 = (363675224167 : Int) * 2562698479719 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082P08LogDown = q11EdgeS003G008082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082P08LogH0 : Rat := ((225505786213980782153757360961168274006155638568876494741565087944985497569662669003751234466586399131489565614713551005268252 : Rat) / 223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685)
def q11EdgeS003G008082P08LogH1 : Rat := ((11507799138043704331543447386521874318099594648458056017212449713603472465920598802114167308751947103 : Rat) / 34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085)
def q11EdgeS003G008082P08LogH2 : Rat := ((1053797788800870126277165702181999047493471545649688765055289587344853864672 : Rat) / 5193097808534905419084125832306160094826037571840262863391786041380709857485)
def q11EdgeS003G008082P08LogH3 : Rat := ((22952162584688266540821394433614639723160460982715 : Rat) / 158147188472090851393674071001010330729708121771577)
def q11EdgeS003G008082P08LogH4 : Rat := ((2719703536872261915003836 : Rat) / 24080552825831604132502857)
def q11EdgeS003G008082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P08LogP1 : Rat := ((132259668672917700843889 : Rat) / 6567423497954073854318961)
def q11EdgeS003G008082P08LogP2 : Rat := ((17492619957469967862690390046729690582748644321 : Rat) / 43131051401479323107365655727548272017193124119521)
def q11EdgeS003G008082P08LogP3 : Rat := ((2313568119796245673006718730895880154243228700145094698790552407404369 : Rat) / 283259880465540295586406863580336005172329322100377974366824693166220537681)
def q11EdgeS003G008082P08LogP4 : Rat := ((305991752976476620277313975079037669457339695095253881650389278468977713677163437963365551041 : Rat) / 1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441)
def q11EdgeS003G008082P08LogP5 : Rat := ((40470367865314076497761490124063156819167048096586802345676238951557401014410057743575820959028121753208917202438449 : Rat) / 12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801)
def q11EdgeS003G008082P08LogP6 : Rat := ((5352597444937535369554093828983619716411710098593341677335390535209249645731530774211473711192221420272443222616592876723967421695880288161 : Rat) / 80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761)
theorem q11EdgeS003G008082P08LogH6_exact : hsum (q11EdgeS003G008082P08LogY ^ 2) 6 0 = q11EdgeS003G008082P08LogH6 := by
  have hBridge1 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt2 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge6 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge8 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082P08LogH5_exact : hsum (q11EdgeS003G008082P08LogY ^ 2) 5 1 = q11EdgeS003G008082P08LogH5 := by
  have hBridge1 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt2 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge6 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge8 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132259668672917700843889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6567423497954073854318961 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH6)) = q11EdgeS003G008082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 5 0 q11EdgeS003G008082P08LogH6 q11EdgeS003G008082P08LogH5 q11EdgeS003G008082P08LogH6_exact hBridge32
theorem q11EdgeS003G008082P08LogH4_exact : hsum (q11EdgeS003G008082P08LogY ^ 2) 4 2 = q11EdgeS003G008082P08LogH4 := by
  have hBridge1 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt2 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge6 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge8 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P08LogH4 = N3.frac (2719703536872261915003836) (24080552825831604132502857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72241658477494812397508571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132259668672917700843889 : Int) * (1 : Int) * (72241658477494812397508571 : Int) = (132259668672917700843889 : Int) * 6567423497954073854318961 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH5) = N3.frac (132259668672917700843889) (72241658477494812397508571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72241658477494812397508571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24080552825831604132502857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72241658477494812397508571 + (132259668672917700843889 : Int) * 9) * (24080552825831604132502857 : Int) = (2719703536872261915003836 : Int) * 9 * 72241658477494812397508571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH5)) = N3.frac (2719703536872261915003836) (24080552825831604132502857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24080552825831604132502857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24080552825831604132502857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2719703536872261915003836 : Int) * 24080552825831604132502857 = (2719703536872261915003836 : Int) * 24080552825831604132502857 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH5)) = q11EdgeS003G008082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 4 1 q11EdgeS003G008082P08LogH5 q11EdgeS003G008082P08LogH4 q11EdgeS003G008082P08LogH5_exact hBridge32
theorem q11EdgeS003G008082P08LogH3_exact : hsum (q11EdgeS003G008082P08LogY ^ 2) 3 3 = q11EdgeS003G008082P08LogH3 := by
  have hBridge1 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt2 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge6 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge8 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P08LogH3 = N3.frac (22952162584688266540821394433614639723160460982715) (158147188472090851393674071001010330729708121771577) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P08LogH4 = N3.frac (2719703536872261915003836) (24080552825831604132502857) := rfl
  have hInt19 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24080552825831604132502857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158147188472090851393674071001010330729708121771577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132259668672917700843889 : Int) * (2719703536872261915003836 : Int) * (158147188472090851393674071001010330729708121771577 : Int) = (359707088675287770296527147756021047487872158204 : Int) * 6567423497954073854318961 * 24080552825831604132502857 := rfl
  have hBridge23 : ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH4) = N3.frac (359707088675287770296527147756021047487872158204) (158147188472090851393674071001010330729708121771577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158147188472090851393674071001010330729708121771577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158147188472090851393674071001010330729708121771577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158147188472090851393674071001010330729708121771577 + (359707088675287770296527147756021047487872158204 : Int) * 7) * (158147188472090851393674071001010330729708121771577 : Int) = (22952162584688266540821394433614639723160460982715 : Int) * 7 * 158147188472090851393674071001010330729708121771577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH4)) = N3.frac (22952162584688266540821394433614639723160460982715) (158147188472090851393674071001010330729708121771577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158147188472090851393674071001010330729708121771577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158147188472090851393674071001010330729708121771577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22952162584688266540821394433614639723160460982715 : Int) * 158147188472090851393674071001010330729708121771577 = (22952162584688266540821394433614639723160460982715 : Int) * 158147188472090851393674071001010330729708121771577 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH4)) = q11EdgeS003G008082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 3 2 q11EdgeS003G008082P08LogH4 q11EdgeS003G008082P08LogH3 q11EdgeS003G008082P08LogH4_exact hBridge32
theorem q11EdgeS003G008082P08LogH2_exact : hsum (q11EdgeS003G008082P08LogY ^ 2) 2 4 = q11EdgeS003G008082P08LogH2 := by
  have hBridge1 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt2 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge6 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge8 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P08LogH2 = N3.frac (1053797788800870126277165702181999047493471545649688765055289587344853864672) (5193097808534905419084125832306160094826037571840262863391786041380709857485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P08LogH3 = N3.frac (22952162584688266540821394433614639723160460982715) (158147188472090851393674071001010330729708121771577) := rfl
  have hInt19 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158147188472090851393674071001010330729708121771577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1038619561706981083816825166461232018965207514368052572678357208276141971497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132259668672917700843889 : Int) * (22952162584688266540821394433614639723160460982715 : Int) * (1038619561706981083816825166461232018965207514368052572678357208276141971497 : Int) = (3035645418777808492068107144153405705652806256327238475386475813742378635 : Int) * 6567423497954073854318961 * 158147188472090851393674071001010330729708121771577 := rfl
  have hBridge23 : ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH3) = N3.frac (3035645418777808492068107144153405705652806256327238475386475813742378635) (1038619561706981083816825166461232018965207514368052572678357208276141971497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1038619561706981083816825166461232018965207514368052572678357208276141971497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5193097808534905419084125832306160094826037571840262863391786041380709857485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1038619561706981083816825166461232018965207514368052572678357208276141971497 + (3035645418777808492068107144153405705652806256327238475386475813742378635 : Int) * 5) * (5193097808534905419084125832306160094826037571840262863391786041380709857485 : Int) = (1053797788800870126277165702181999047493471545649688765055289587344853864672 : Int) * 5 * 1038619561706981083816825166461232018965207514368052572678357208276141971497 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH3)) = N3.frac (1053797788800870126277165702181999047493471545649688765055289587344853864672) (5193097808534905419084125832306160094826037571840262863391786041380709857485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5193097808534905419084125832306160094826037571840262863391786041380709857485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5193097808534905419084125832306160094826037571840262863391786041380709857485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1053797788800870126277165702181999047493471545649688765055289587344853864672 : Int) * 5193097808534905419084125832306160094826037571840262863391786041380709857485 = (1053797788800870126277165702181999047493471545649688765055289587344853864672 : Int) * 5193097808534905419084125832306160094826037571840262863391786041380709857485 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH3)) = q11EdgeS003G008082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 2 3 q11EdgeS003G008082P08LogH3 q11EdgeS003G008082P08LogH2 q11EdgeS003G008082P08LogH3_exact hBridge32
theorem q11EdgeS003G008082P08LogH1_exact : hsum (q11EdgeS003G008082P08LogY ^ 2) 1 5 = q11EdgeS003G008082P08LogH1 := by
  have hBridge1 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt2 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge6 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge8 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P08LogH1 = N3.frac (11507799138043704331543447386521874318099594648458056017212449713603472465920598802114167308751947103) (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P08LogH2 = N3.frac (1053797788800870126277165702181999047493471545649688765055289587344853864672) (5193097808534905419084125832306160094826037571840262863391786041380709857485) := rfl
  have hInt19 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5193097808534905419084125832306160094826037571840262863391786041380709857485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132259668672917700843889 : Int) * (1053797788800870126277165702181999047493471545649688765055289587344853864672 : Int) * (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 : Int) = (139374946395056386206791657318095466422909646485237312073794381149703417853827092922054877404189408 : Int) * 6567423497954073854318961 * 5193097808534905419084125832306160094826037571840262863391786041380709857485 := rfl
  have hBridge23 : ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH2) = N3.frac (139374946395056386206791657318095466422909646485237312073794381149703417853827092922054877404189408) (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 + (139374946395056386206791657318095466422909646485237312073794381149703417853827092922054877404189408 : Int) * 3) * (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 : Int) = (11507799138043704331543447386521874318099594648458056017212449713603472465920598802114167308751947103 : Int) * 3 * 34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH2)) = N3.frac (11507799138043704331543447386521874318099594648458056017212449713603472465920598802114167308751947103) (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11507799138043704331543447386521874318099594648458056017212449713603472465920598802114167308751947103 : Int) * 34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 = (11507799138043704331543447386521874318099594648458056017212449713603472465920598802114167308751947103 : Int) * 34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH2)) = q11EdgeS003G008082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 1 4 q11EdgeS003G008082P08LogH2 q11EdgeS003G008082P08LogH1 q11EdgeS003G008082P08LogH2_exact hBridge32
theorem q11EdgeS003G008082P08LogH0_exact : hsum (q11EdgeS003G008082P08LogY ^ 2) 0 6 = q11EdgeS003G008082P08LogH0 := by
  have hBridge1 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt2 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge6 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge8 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P08LogH0 = N3.frac (225505786213980782153757360961168274006155638568876494741565087944985497569662669003751234466586399131489565614713551005268252) (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P08LogH1 = N3.frac (11507799138043704331543447386521874318099594648458056017212449713603472465920598802114167308751947103) (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085) := rfl
  have hInt19 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132259668672917700843889 : Int) * (11507799138043704331543447386521874318099594648458056017212449713603472465920598802114167308751947103 : Int) * (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 : Int) = (1522017701152148242125755403983668442100757716528844798961373314454272858942904092072555970686674823534214455087794988803567 : Int) * 6567423497954073854318961 * 34105272574945943836009967187611336555030055005918456115415965997361307144200315127576337294043273085 := rfl
  have hBridge23 : ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH1) = N3.frac (1522017701152148242125755403983668442100757716528844798961373314454272858942904092072555970686674823534214455087794988803567) (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 + (1522017701152148242125755403983668442100757716528844798961373314454272858942904092072555970686674823534214455087794988803567 : Int) * 1) * (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 : Int) = (225505786213980782153757360961168274006155638568876494741565087944985497569662669003751234466586399131489565614713551005268252 : Int) * 1 * 223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH1)) = N3.frac (225505786213980782153757360961168274006155638568876494741565087944985497569662669003751234466586399131489565614713551005268252) (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (225505786213980782153757360961168274006155638568876494741565087944985497569662669003751234466586399131489565614713551005268252 : Int) * 223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 = (225505786213980782153757360961168274006155638568876494741565087944985497569662669003751234466586399131489565614713551005268252 : Int) * 223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P08LogY ^ 2) * q11EdgeS003G008082P08LogH1)) = q11EdgeS003G008082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 0 5 q11EdgeS003G008082P08LogH1 q11EdgeS003G008082P08LogH0 q11EdgeS003G008082P08LogH1_exact hBridge32
theorem q11EdgeS003G008082P08LogP0_exact : (q11EdgeS003G008082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P08LogP0 := by
  have hBridge1 : q11EdgeS003G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082P08LogP1_exact : (q11EdgeS003G008082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P08LogP1 := by
  have hBridge1 : q11EdgeS003G008082P08LogP1 = N3.frac (132259668672917700843889) (6567423497954073854318961) := rfl
  have hBridge2 : q11EdgeS003G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt4 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge8 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge10 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132259668672917700843889 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 1 * 6567423497954073854318961 := rfl
  have hBridge15 : (q11EdgeS003G008082P08LogP0 * (q11EdgeS003G008082P08LogY ^ 2)) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132259668672917700843889 : Int) * 6567423497954073854318961 = (132259668672917700843889 : Int) * 6567423497954073854318961 := rfl
  have hBridge19 : (q11EdgeS003G008082P08LogP0 * (q11EdgeS003G008082P08LogY ^ 2)) = q11EdgeS003G008082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 0 q11EdgeS003G008082P08LogP0 q11EdgeS003G008082P08LogP1 q11EdgeS003G008082P08LogP0_exact hBridge19
theorem q11EdgeS003G008082P08LogP2_exact : (q11EdgeS003G008082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P08LogP2 := by
  have hBridge1 : q11EdgeS003G008082P08LogP2 = N3.frac (17492619957469967862690390046729690582748644321) (43131051401479323107365655727548272017193124119521) := rfl
  have hBridge2 : q11EdgeS003G008082P08LogP1 = N3.frac (132259668672917700843889) (6567423497954073854318961) := rfl
  have hBridge3 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt4 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge8 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge10 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge9.trans hBridge8
  have hInt11 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43131051401479323107365655727548272017193124119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132259668672917700843889 : Int) * (132259668672917700843889 : Int) * (43131051401479323107365655727548272017193124119521 : Int) = (17492619957469967862690390046729690582748644321 : Int) * 6567423497954073854318961 * 6567423497954073854318961 := rfl
  have hBridge15 : (q11EdgeS003G008082P08LogP1 * (q11EdgeS003G008082P08LogY ^ 2)) = N3.frac (17492619957469967862690390046729690582748644321) (43131051401479323107365655727548272017193124119521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43131051401479323107365655727548272017193124119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43131051401479323107365655727548272017193124119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17492619957469967862690390046729690582748644321 : Int) * 43131051401479323107365655727548272017193124119521 = (17492619957469967862690390046729690582748644321 : Int) * 43131051401479323107365655727548272017193124119521 := rfl
  have hBridge19 : (q11EdgeS003G008082P08LogP1 * (q11EdgeS003G008082P08LogY ^ 2)) = q11EdgeS003G008082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 1 q11EdgeS003G008082P08LogP1 q11EdgeS003G008082P08LogP2 q11EdgeS003G008082P08LogP1_exact hBridge19
theorem q11EdgeS003G008082P08LogP3_exact : (q11EdgeS003G008082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P08LogP3 := by
  have hBridge1 : q11EdgeS003G008082P08LogP3 = N3.frac (2313568119796245673006718730895880154243228700145094698790552407404369) (283259880465540295586406863580336005172329322100377974366824693166220537681) := rfl
  have hBridge2 : q11EdgeS003G008082P08LogP2 = N3.frac (17492619957469967862690390046729690582748644321) (43131051401479323107365655727548272017193124119521) := rfl
  have hBridge3 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt4 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge8 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge10 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge9.trans hBridge8
  have hInt11 : (43131051401479323107365655727548272017193124119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (283259880465540295586406863580336005172329322100377974366824693166220537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17492619957469967862690390046729690582748644321 : Int) * (132259668672917700843889 : Int) * (283259880465540295586406863580336005172329322100377974366824693166220537681 : Int) = (2313568119796245673006718730895880154243228700145094698790552407404369 : Int) * 43131051401479323107365655727548272017193124119521 * 6567423497954073854318961 := rfl
  have hBridge15 : (q11EdgeS003G008082P08LogP2 * (q11EdgeS003G008082P08LogY ^ 2)) = N3.frac (2313568119796245673006718730895880154243228700145094698790552407404369) (283259880465540295586406863580336005172329322100377974366824693166220537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (283259880465540295586406863580336005172329322100377974366824693166220537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283259880465540295586406863580336005172329322100377974366824693166220537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2313568119796245673006718730895880154243228700145094698790552407404369 : Int) * 283259880465540295586406863580336005172329322100377974366824693166220537681 = (2313568119796245673006718730895880154243228700145094698790552407404369 : Int) * 283259880465540295586406863580336005172329322100377974366824693166220537681 := rfl
  have hBridge19 : (q11EdgeS003G008082P08LogP2 * (q11EdgeS003G008082P08LogY ^ 2)) = q11EdgeS003G008082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 2 q11EdgeS003G008082P08LogP2 q11EdgeS003G008082P08LogP3 q11EdgeS003G008082P08LogP2_exact hBridge19
theorem q11EdgeS003G008082P08LogP4_exact : (q11EdgeS003G008082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P08LogP4 := by
  have hBridge1 : q11EdgeS003G008082P08LogP4 = N3.frac (305991752976476620277313975079037669457339695095253881650389278468977713677163437963365551041) (1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441) := rfl
  have hBridge2 : q11EdgeS003G008082P08LogP3 = N3.frac (2313568119796245673006718730895880154243228700145094698790552407404369) (283259880465540295586406863580336005172329322100377974366824693166220537681) := rfl
  have hBridge3 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt4 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge8 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge10 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge9.trans hBridge8
  have hInt11 : (283259880465540295586406863580336005172329322100377974366824693166220537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2313568119796245673006718730895880154243228700145094698790552407404369 : Int) * (132259668672917700843889 : Int) * (1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441 : Int) = (305991752976476620277313975079037669457339695095253881650389278468977713677163437963365551041 : Int) * 283259880465540295586406863580336005172329322100377974366824693166220537681 * 6567423497954073854318961 := rfl
  have hBridge15 : (q11EdgeS003G008082P08LogP3 * (q11EdgeS003G008082P08LogY ^ 2)) = N3.frac (305991752976476620277313975079037669457339695095253881650389278468977713677163437963365551041) (1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305991752976476620277313975079037669457339695095253881650389278468977713677163437963365551041 : Int) * 1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441 = (305991752976476620277313975079037669457339695095253881650389278468977713677163437963365551041 : Int) * 1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441 := rfl
  have hBridge19 : (q11EdgeS003G008082P08LogP3 * (q11EdgeS003G008082P08LogY ^ 2)) = q11EdgeS003G008082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 3 q11EdgeS003G008082P08LogP3 q11EdgeS003G008082P08LogP4 q11EdgeS003G008082P08LogP3_exact hBridge19
theorem q11EdgeS003G008082P08LogP5_exact : (q11EdgeS003G008082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P08LogP5 := by
  have hBridge1 : q11EdgeS003G008082P08LogP5 = N3.frac (40470367865314076497761490124063156819167048096586802345676238951557401014410057743575820959028121753208917202438449) (12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801) := rfl
  have hBridge2 : q11EdgeS003G008082P08LogP4 = N3.frac (305991752976476620277313975079037669457339695095253881650389278468977713677163437963365551041) (1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441) := rfl
  have hBridge3 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt4 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge8 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge10 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge9.trans hBridge8
  have hInt11 : (1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305991752976476620277313975079037669457339695095253881650389278468977713677163437963365551041 : Int) * (132259668672917700843889 : Int) * (12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801 : Int) = (40470367865314076497761490124063156819167048096586802345676238951557401014410057743575820959028121753208917202438449 : Int) * 1860287594997051481964180028415163812092548454868279424477234508946980389683653552413254761493269441 * 6567423497954073854318961 := rfl
  have hBridge15 : (q11EdgeS003G008082P08LogP4 * (q11EdgeS003G008082P08LogY ^ 2)) = N3.frac (40470367865314076497761490124063156819167048096586802345676238951557401014410057743575820959028121753208917202438449) (12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40470367865314076497761490124063156819167048096586802345676238951557401014410057743575820959028121753208917202438449 : Int) * 12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801 = (40470367865314076497761490124063156819167048096586802345676238951557401014410057743575820959028121753208917202438449 : Int) * 12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801 := rfl
  have hBridge19 : (q11EdgeS003G008082P08LogP4 * (q11EdgeS003G008082P08LogY ^ 2)) = q11EdgeS003G008082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 4 q11EdgeS003G008082P08LogP4 q11EdgeS003G008082P08LogP5 q11EdgeS003G008082P08LogP4_exact hBridge19
theorem q11EdgeS003G008082P08LogP6_exact : (q11EdgeS003G008082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P08LogP6 := by
  have hBridge1 : q11EdgeS003G008082P08LogP6 = N3.frac (5352597444937535369554093828983619716411710098593341677335390535209249645731530774211473711192221420272443222616592876723967421695880288161) (80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761) := rfl
  have hBridge2 : q11EdgeS003G008082P08LogP5 = N3.frac (40470367865314076497761490124063156819167048096586802345676238951557401014410057743575820959028121753208917202438449) (12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801) := rfl
  have hBridge3 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hInt4 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge8 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge10 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge9.trans hBridge8
  have hInt11 : (12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40470367865314076497761490124063156819167048096586802345676238951557401014410057743575820959028121753208917202438449 : Int) * (132259668672917700843889 : Int) * (80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761 : Int) = (5352597444937535369554093828983619716411710098593341677335390535209249645731530774211473711192221420272443222616592876723967421695880288161 : Int) * 12217296464336107304270814848573705758039357137400780905960202616210794075130168995182473372503621325888473699615950328170801 * 6567423497954073854318961 := rfl
  have hBridge15 : (q11EdgeS003G008082P08LogP5 * (q11EdgeS003G008082P08LogY ^ 2)) = N3.frac (5352597444937535369554093828983619716411710098593341677335390535209249645731530774211473711192221420272443222616592876723967421695880288161) (80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5352597444937535369554093828983619716411710098593341677335390535209249645731530774211473711192221420272443222616592876723967421695880288161 : Int) * 80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761 = (5352597444937535369554093828983619716411710098593341677335390535209249645731530774211473711192221420272443222616592876723967421695880288161 : Int) * 80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761 := rfl
  have hBridge19 : (q11EdgeS003G008082P08LogP5 * (q11EdgeS003G008082P08LogY ^ 2)) = q11EdgeS003G008082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08LogY ^ 2) 5 q11EdgeS003G008082P08LogP5 q11EdgeS003G008082P08LogP6 q11EdgeS003G008082P08LogP5_exact hBridge19
def q11EdgeS003G008082P08LogPositive : QI := ⟨((314186245597 : Rat) / 1099511627776), ((314186245641 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P08LogPositive_exact : logPos q11EdgeS003G008082P08LogArgument q11EdgeS003G008082P08LogK = q11EdgeS003G008082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082P08LogArgument q11EdgeS003G008082P08LogK q11EdgeS003G008082P08LogDown q11EdgeS003G008082P08LogUp q11EdgeS003G008082P08LogY q11EdgeS003G008082P08LogH0 q11EdgeS003G008082P08LogP6 q11EdgeS003G008082P08LogPositive
    q11EdgeS003G008082P08LogDown_exact q11EdgeS003G008082P08LogUp_exact q11EdgeS003G008082P08LogY_exact q11EdgeS003G008082P08LogH0_exact q11EdgeS003G008082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P08LogDown = N3.frac (1463186851943) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P08LogUp = N3.frac (182898356493) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G008082P08LogY = N3.frac (363675224167) (2562698479719) := rfl
  have hBridge7 : q11EdgeS003G008082P08LogH0 = N3.frac (225505786213980782153757360961168274006155638568876494741565087944985497569662669003751234466586399131489565614713551005268252) (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685) := rfl
  have hBridge8 : q11EdgeS003G008082P08LogP6 = N3.frac (5352597444937535369554093828983619716411710098593341677335390535209249645731530774211473711192221420272443222616592876723967421695880288161) (80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1463186851943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1463186851942 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2562698479719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562698479718 rfl
  have hInt15 : (0 : Int) * 2562698479719 ≤ (363675224167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363675224167 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G008082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363675224167 : Int) * (225505786213980782153757360961168274006155638568876494741565087944985497569662669003751234466586399131489565614713551005268252 : Int) * (574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 : Int) = (82010867352325039179197701308879206631397130994427190294475880090813670192211104848510752758538785375417801883552405815333519744068246084 : Int) * 2562698479719 * 223983768512828633911631605557184605564054880852347649942603714630531224710719764911678678495899724307955351159625756016464685 := rfl
  have hBridge21 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0) = N3.frac (82010867352325039179197701308879206631397130994427190294475880090813670192211104848510752758538785375417801883552405815333519744068246084) (574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (82010867352325039179197701308879206631397130994427190294475880090813670192211104848510752758538785375417801883552405815333519744068246084 : Int) * (574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 : Int) = (164021734704650078358395402617758413262794261988854380588951760181627340384422209697021505517077570750835603767104811630667039488136492168 : Int) * 1 * 574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) = N3.frac (164021734704650078358395402617758413262794261988854380588951760181627340384422209697021505517077570750835603767104811630667039488136492168) (574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (205621084946431842756466781821816951437633413642650635856982341364805147021495737927354531043944366883680028852586226709067397971120256348773727431216042722249159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363675224167 : Int) * (5352597444937535369554093828983619716411710098593341677335390535209249645731530774211473711192221420272443222616592876723967421695880288161 : Int) * (205621084946431842756466781821816951437633413642650635856982341364805147021495737927354531043944366883680028852586226709067397971120256348773727431216042722249159 : Int) = (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887 : Int) * 2562698479719 * 80236159881352176742668042432563768235888535945491064738004343982045194673253342558871272403059760049859561093038445699710721025884781012960740857761 := rfl
  have hBridge31 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) = N3.frac (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887) (205621084946431842756466781821816951437633413642650635856982341364805147021495737927354531043944366883680028852586226709067397971120256348773727431216042722249159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2562698479719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (363675224167 : Int) * (363675224167 : Int) * (6567423497954073854318961 : Int) = (132259668672917700843889 : Int) * 2562698479719 * 2562698479719 := rfl
  have hBridge36 : (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) = N3.frac (132259668672917700843889) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G008082P08LogY ^ 2) = (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogY) := pow_two q11EdgeS003G008082P08LogY
  have hBridge38 : (q11EdgeS003G008082P08LogY ^ 2) = N3.frac (132259668672917700843889) (6567423497954073854318961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6567423497954073854318961 - (132259668672917700843889 : Int) * 1) * (6567423497954073854318961 : Int) = (6435163829281156153475072 : Int) * 1 * 6567423497954073854318961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2)) = N3.frac (6435163829281156153475072) (6567423497954073854318961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (205621084946431842756466781821816951437633413642650635856982341364805147021495737927354531043944366883680028852586226709067397971120256348773727431216042722249159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6567423497954073854318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (201480134301836893119591838202196615303029905551452455971822943514026236395363407686571855034369085429871031011544704978713350503069712282148963160992119330439168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6435163829281156153475072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887 : Int) * 6567423497954073854318961 * (201480134301836893119591838202196615303029905551452455971822943514026236395363407686571855034369085429871031011544704978713350503069712282148963160992119330439168 : Int) = (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887 : Int) * 205621084946431842756466781821816951437633413642650635856982341364805147021495737927354531043944366883680028852586226709067397971120256348773727431216042722249159 * (6435163829281156153475072 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))) = N3.frac (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887) (201480134301836893119591838202196615303029905551452455971822943514026236395363407686571855034369085429871031011544704978713350503069712282148963160992119330439168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (201480134301836893119591838202196615303029905551452455971822943514026236395363407686571855034369085429871031011544704978713350503069712282148963160992119330439168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (100740067150918446559795919101098307651514952775726227985911471757013118197681703843285927517184542714935515505772352489356675251534856141074481580496059665219584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887 : Int) * (100740067150918446559795919101098307651514952775726227985911471757013118197681703843285927517184542714935515505772352489356675251534856141074481580496059665219584 : Int) = (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887 : Int) * 1 * 201480134301836893119591838202196615303029905551452455971822943514026236395363407686571855034369085429871031011544704978713350503069712282148963160992119330439168 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2)))) = N3.frac (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887) (100740067150918446559795919101098307651514952775726227985911471757013118197681703843285927517184542714935515505772352489356675251534856141074481580496059665219584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G008082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G008082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G008082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((182898356493 : Int) * 1099511627776 - (1463186851943 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G008082P08LogUp - q11EdgeS003G008082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1463186851943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1463186851943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1463186851943 : Int) = (1 : Int) * 1099511627776 * (1463186851943 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G008082P08LogUp - q11EdgeS003G008082P08LogDown) / q11EdgeS003G008082P08LogDown) = N3.frac (1) (1463186851943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (100740067150918446559795919101098307651514952775726227985911471757013118197681703843285927517184542714935515505772352489356675251534856141074481580496059665219584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((164021734704650078358395402617758413262794261988854380588951760181627340384422209697021505517077570750835603767104811630667039488136492168 : Int) * 100740067150918446559795919101098307651514952775726227985911471757013118197681703843285927517184542714935515505772352489356675251534856141074481580496059665219584 - (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887 : Int) * 574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515) * (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) = (1583260101473907464393259572480610879847064008414759642983260743129449509547146992318476003798227500654429062925587144263906451162426937921087796928512081251575359 : Int) * 574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 * 100740067150918446559795919101098307651514952775726227985911471757013118197681703843285927517184542714935515505772352489356675251534856141074481580496059665219584 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))))) = N3.frac (1583260101473907464393259572480610879847064008414759642983260743129449509547146992318476003798227500654429062925587144263906451162426937921087796928512081251575359) (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G008082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1583260101473907464393259572480610879847064008414759642983260743129449509547146992318476003798227500654429062925587144263906451162426937921087796928512081251575359 : Int) * 1 + (0 : Int) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120) * (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) = (1583260101473907464393259572480610879847064008414759642983260743129449509547146992318476003798227500654429062925587144263906451162426937921087796928512081251575359 : Int) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))))) + ((q11EdgeS003G008082P08LogK : Rat) * L2.lo)) = N3.frac (1583260101473907464393259572480610879847064008414759642983260743129449509547146992318476003798227500654429062925587144263906451162426937921087796928512081251575359) (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (100740067150918446559795919101098307651514952775726227985911471757013118197681703843285927517184542714935515505772352489356675251534856141074481580496059665219584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((164021734704650078358395402617758413262794261988854380588951760181627340384422209697021505517077570750835603767104811630667039488136492168 : Int) * 100740067150918446559795919101098307651514952775726227985911471757013118197681703843285927517184542714935515505772352489356675251534856141074481580496059665219584 + (1946607075663369614835076260088169262137109638969751205878571936134713971163279789011416764581258541844279907197869298736364248666854283097348231186887 : Int) * 574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515) * (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) = (1583260101688034242716230230112469268456762627249841703269933375776092422521965529146436780589483344758367502528457934055672074023427005274441768069220386682132929 : Int) * 574002863049558361673709923752188060596834111633393005419972937092144487347520707101404029689669201059068407794103708636390065782552223515 * 100740067150918446559795919101098307651514952775726227985911471757013118197681703843285927517184542714935515505772352489356675251534856141074481580496059665219584 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))))) = N3.frac (1583260101688034242716230230112469268456762627249841703269933375776092422521965529146436780589483344758367502528457934055672074023427005274441768069220386682132929) (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1463186851943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1583260101688034242716230230112469268456762627249841703269933375776092422521965529146436780589483344758367502528457934055672074023427005274441768069220386682132929 : Int) * 1463186851943 + (1 : Int) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120) * (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) = (1583260101691820979650028456018079903637060306090732688870859024825375905929349837746753125765060932362642306620782512424751063228253539297664066356440621688248769 : Int) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 * 1463186851943 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))))) + ((q11EdgeS003G008082P08LogUp - q11EdgeS003G008082P08LogDown) / q11EdgeS003G008082P08LogDown)) = N3.frac (1583260101691820979650028456018079903637060306090732688870859024825375905929349837746753125765060932362642306620782512424751063228253539297664066356440621688248769) (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G008082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1583260101691820979650028456018079903637060306090732688870859024825375905929349837746753125765060932362642306620782512424751063228253539297664066356440621688248769 : Int) * 1 + (0 : Int) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120) * (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Int) = (1583260101691820979650028456018079903637060306090732688870859024825375905929349837746753125765060932362642306620782512424751063228253539297664066356440621688248769 : Int) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))))) + ((q11EdgeS003G008082P08LogUp - q11EdgeS003G008082P08LogDown) / q11EdgeS003G008082P08LogDown)) + ((q11EdgeS003G008082P08LogK : Rat) * L2.hi)) = N3.frac (1583260101691820979650028456018079903637060306090732688870859024825375905929349837746753125765060932362642306620782512424751063228253539297664066356440621688248769) (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (314186245597 : Int) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 ≤ (1583260101473907464393259572480610879847064008414759642983260743129449509547146992318476003798227500654429062925587144263906451162426937921087796928512081251575359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 850501643772771571369422886304133521405972469437838724324542158569683155127301903340103260741717331942983178506234991131876433273553824922726573891674372722130944 rfl
  have hInt114 : (1583260101473907464393259572480610879847064008414759642983260743129449509547146992318476003798227500654429062925587144263906451162426937921087796928512081251575359 : Int) * 1099511627776 < ((314186245597 : Int)+1) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4690202049527742989419352664256273399427349933227103814900588788066038345745191808040622752703432517378470174311244395782740705560863262836369913035608908864946175 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))))) + ((q11EdgeS003G008082P08LogK : Rat) * L2.lo))) = N3.frac (314186245597) 1099511627776 := root129_rdn_cert (314186245597 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((314186245641 : Int)-1) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 < (1583260101691820979650028456018079903637060306090732688870859024825375905929349837746753125765060932362642306620782512424751063228253539297664066356440621688248769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2198686706210811197960809646723133968295678643419238976312529407715306631073970546942397864353949654945717444220484153299596005914875407796831447353112140074450943 rfl
  have hInt118 : (1583260101691820979650028456018079903637060306090732688870859024825375905929349837746753125765060932362642306620782512424751063228253539297664066356440621688248769 : Int) * 1099511627776 ≤ (314186245641 : Int) * 5540703693300514560788775550560406920833322402664942539225130946635721500872493711380726013445149849321453352817479386914617138834417087759096486927283281587077120 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3342016987089703362827965903837272952537643759245703562912601538920414869798523164438328149091200194375735908596995233615021132919541679962265039574171141512626176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))))) + ((q11EdgeS003G008082P08LogUp - q11EdgeS003G008082P08LogDown) / q11EdgeS003G008082P08LogDown)) + ((q11EdgeS003G008082P08LogK : Rat) * L2.hi))) = N3.frac (314186245641) 1099511627776 := root129_rup_cert (314186245641 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G008082P08LogPositive.lo = N3.frac (314186245597) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G008082P08LogPositive.hi = N3.frac (314186245641) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (314186245597 : Int) * 1099511627776 = (314186245597 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))))) + ((q11EdgeS003G008082P08LogK : Rat) * L2.lo))) = q11EdgeS003G008082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (314186245641 : Int) * 1099511627776 = (314186245641 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P08LogY * q11EdgeS003G008082P08LogP6) / ((1 : Rat) - (q11EdgeS003G008082P08LogY ^ 2))))) + ((q11EdgeS003G008082P08LogUp - q11EdgeS003G008082P08LogDown) / q11EdgeS003G008082P08LogDown)) + ((q11EdgeS003G008082P08LogK : Rat) * L2.hi))) = q11EdgeS003G008082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G008082P08LogValue : QI := ⟨((314186245597 : Rat) / 1099511627776), ((314186245641 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P08LogValue_exact : logI q11EdgeS003G008082P08LogArgument = q11EdgeS003G008082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082P08LogArgument q11EdgeS003G008082P08LogK q11EdgeS003G008082P08LogPositive q11EdgeS003G008082P08LogValue q11EdgeS003G008082P08LogK_exact q11EdgeS003G008082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P08LogArgument = N3.frac (543012303123547651468296378940721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (543012303123547651468296378940721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543012303123547651468296378940720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P08LogPositive.lo = N3.frac (314186245597) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G008082P08LogPositive.hi = N3.frac (314186245641) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G008082P08LogValue.lo = N3.frac (314186245597) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G008082P08LogValue.hi = N3.frac (314186245641) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (314186245597 : Int) * 1099511627776 = (314186245597 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G008082P08LogPositive.lo = q11EdgeS003G008082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314186245641 : Int) * 1099511627776 = (314186245641 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G008082P08LogPositive.hi = q11EdgeS003G008082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082P08AtanMagnitude : Rat := ((3263961874523777 : Rat) / 654550700000000)
def q11EdgeS003G008082P08AtanReduced : Rat := ((654550700000000 : Rat) / 3263961874523777)
def q11EdgeS003G008082P08AtanRatio : Rat := ((-645759074523777 : Rat) / 13710398198095108)
def q11EdgeS003G008082P08AtanDown : Rat := ((-51786943087 : Rat) / 1099511627776)
def q11EdgeS003G008082P08AtanUp : Rat := ((-25893471543 : Rat) / 549755813888)
def q11EdgeS003G008082P08AtanIndex : Nat := 1
theorem q11EdgeS003G008082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082P08AtanArgument = q11EdgeS003G008082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082P08AtanArgument = N3.frac (3263961874523777) (654550700000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (654550700000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654550699999999 rfl
  have hInt5 : (0 : Int) * 654550700000000 ≤ (3263961874523777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3263961874523777 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082P08AtanMagnitude = N3.frac (3263961874523777) (654550700000000) := rfl
  have hInt8 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3263961874523777 : Int) * 654550700000000 = (3263961874523777 : Int) * 654550700000000 := rfl
  have hBridge11 : q11EdgeS003G008082P08AtanArgument = q11EdgeS003G008082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082P08AtanMagnitude = q11EdgeS003G008082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G008082P08AtanMagnitude = N3.frac (3263961874523777) (654550700000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (654550700000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654550699999999 rfl
  have hInt5 : (1 : Int) * 654550700000000 < (3263961874523777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2609411174523776 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (654550700000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 654550700000000 * (3263961874523777 : Int) = (654550700000000 : Int) * 1 * (3263961874523777 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082P08AtanMagnitude) = N3.frac (654550700000000) (3263961874523777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082P08AtanReduced = N3.frac (654550700000000) (3263961874523777) := rfl
  have hInt14 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (654550700000000 : Int) * 3263961874523777 = (654550700000000 : Int) * 3263961874523777 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082P08AtanMagnitude) = q11EdgeS003G008082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082P08AtanIndex_exact : atIdx q11EdgeS003G008082P08AtanReduced = q11EdgeS003G008082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G008082P08AtanReduced = N3.frac (654550700000000) (3263961874523777) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3263961874523777 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3263961874523776 rfl
  have hInt12 : (1 : Int) * 3263961874523777 ≤ (654550700000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1972443725476223 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G008082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3263961874523777 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3263961874523776 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (654550700000000 : Int) * 8 < (3 : Int) * 3263961874523777 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4555480023571330 rfl
  have hBridge25 : q11EdgeS003G008082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G008082P08AtanIndex]
theorem q11EdgeS003G008082P08AtanRatio_exact : (q11EdgeS003G008082P08AtanReduced - (q11EdgeS003G008082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082P08AtanReduced * ((q11EdgeS003G008082P08AtanIndex : Rat) / 4)) = q11EdgeS003G008082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G008082P08AtanReduced = N3.frac (654550700000000) (3263961874523777) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G008082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G008082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G008082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13055847498095108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((654550700000000 : Int) * 4 - (1 : Int) * 3263961874523777) * (13055847498095108 : Int) = (-645759074523777 : Int) * 3263961874523777 * 4 := rfl
  have hBridge16 : (q11EdgeS003G008082P08AtanReduced - ((q11EdgeS003G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-645759074523777) (13055847498095108) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (654550700000000 : Int) * (1 : Int) * (3263961874523777 : Int) = (163637675000000 : Int) * 3263961874523777 * 4 := rfl
  have hBridge22 : (q11EdgeS003G008082P08AtanReduced * ((q11EdgeS003G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (163637675000000) (3263961874523777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3263961874523777 + (163637675000000 : Int) * 1) * (3263961874523777 : Int) = (3427599549523777 : Int) * 1 * 3263961874523777 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082P08AtanReduced * ((q11EdgeS003G008082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3427599549523777) (3263961874523777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13055847498095108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3263961874523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13710398198095108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3427599549523777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-645759074523777 : Int) * 3263961874523777 * (13710398198095108 : Int) = (-645759074523777 : Int) * 13055847498095108 * (3427599549523777 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P08AtanReduced - ((q11EdgeS003G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P08AtanReduced * ((q11EdgeS003G008082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-645759074523777) (13710398198095108) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082P08AtanRatio = N3.frac (-645759074523777) (13710398198095108) := rfl
  have hInt35 : (13710398198095108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13710398198095108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-645759074523777 : Int) * 13710398198095108 = (-645759074523777 : Int) * 13710398198095108 := rfl
  have hBridge38 : ((q11EdgeS003G008082P08AtanReduced - ((q11EdgeS003G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P08AtanReduced * ((q11EdgeS003G008082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082P08AtanDown_exact : rdn q11EdgeS003G008082P08AtanRatio = q11EdgeS003G008082P08AtanDown := by
  have hBridge1 : q11EdgeS003G008082P08AtanRatio = N3.frac (-645759074523777) (13710398198095108) := rfl
  have hInt2 : 0 < (13710398198095108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-51786943087 : Int) * 13710398198095108 ≤ (-645759074523777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4097368523488444 rfl
  have hInt4 : (-645759074523777 : Int) * 1099511627776 < ((-51786943087 : Int)+1) * 13710398198095108 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9613029674606663 rfl
  have hBridge5 : (rdn q11EdgeS003G008082P08AtanRatio) = N3.frac (-51786943087) 1099511627776 := root129_rdn_cert (-51786943087 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51786943087 : Int) * 1099511627776 = (-51786943087 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082P08AtanRatio) = q11EdgeS003G008082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082P08AtanUp_exact : rup q11EdgeS003G008082P08AtanRatio = q11EdgeS003G008082P08AtanUp := by
  have hBridge1 : q11EdgeS003G008082P08AtanRatio = N3.frac (-645759074523777) (13710398198095108) := rfl
  have hInt2 : 0 < (13710398198095108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-51786943086 : Int)-1) * 13710398198095108 < (-645759074523777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4097368523488443 rfl
  have hInt4 : (-645759074523777 : Int) * 1099511627776 ≤ (-51786943086 : Int) * 13710398198095108 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9613029674606664 rfl
  have hBridge5 : (rup q11EdgeS003G008082P08AtanRatio) = N3.frac (-51786943086) 1099511627776 := root129_rup_cert (-51786943086 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P08AtanUp = N3.frac (-25893471543) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51786943086 : Int) * 549755813888 = (-25893471543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082P08AtanRatio) = q11EdgeS003G008082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082P08AtanH0 : Rat := ((812808020868128387612136623373308201711866445593168721262116143048503524613527646518842696201595798505888737235875284549583 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G008082P08AtanH1 : Rat := ((223980586435849922339951217028212003319130996295377787785787595489083534502891061690906802669134353 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G008082P08AtanH2 : Rat := ((111135287629416992268471180977155026113527572618331364343380594759840135183 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G008082P08AtanH3 : Rat := ((13130860508413351501560399861882848529843368554589 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G008082P08AtanH4 : Rat := ((1206731548044750484360165 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G008082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P08AtanP1 : Rat := ((2681887474296177089569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G008082P08AtanP2 : Rat := ((7192520424786727929289475185797563448605761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G008082P08AtanP3 : Rat := ((19289530435854944521086321866459910903169001056357383003866407009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G008082P08AtanP4 : Rat := ((51732350060974253175710496998904445134988231126653278457302826769633484368014802389121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G008082P08AtanP5 : Rat := ((138740341644431922706066736945901713695303203737605990661834156775128002763860332202935965256274525608178849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G008082P08AtanP6 : Rat := ((372085984435774245945193139944704434402685808100559900051339579990449058000045079486564732411976910600346179295143997159244326081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G008082P08AtanH6_exact : hsum (-q11EdgeS003G008082P08AtanDown ^ 2) 6 0 = q11EdgeS003G008082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge8 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (-2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082P08AtanH5_exact : hsum (-q11EdgeS003G008082P08AtanDown ^ 2) 5 1 = q11EdgeS003G008082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge8 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (-2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2681887474296177089569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH6)) = q11EdgeS003G008082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P08AtanDown ^ 2) 5 0 q11EdgeS003G008082P08AtanH6 q11EdgeS003G008082P08AtanH5 q11EdgeS003G008082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_664e81138e7eeb8f : q11EdgeS003G008082P08AtanH4 = N3.frac (1206731548044750484360165) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanH4_exact : hsum (-q11EdgeS003G008082P08AtanDown ^ 2) 4 2 = q11EdgeS003G008082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge8 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (-2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P08AtanH4 = N3.frac (1206731548044750484360165) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_664e81138e7eeb8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2681887474296177089569 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-243807952208743371779 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH5) = N3.frac (-243807952208743371779) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-243807952208743371779 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206731548044750484360165 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH5)) = N3.frac (1206731548044750484360165) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206731548044750484360165 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206731548044750484360165 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH5)) = q11EdgeS003G008082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P08AtanDown ^ 2) 4 1 q11EdgeS003G008082P08AtanH5 q11EdgeS003G008082P08AtanH4 q11EdgeS003G008082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_750cb96691bdafdf : q11EdgeS003G008082P08AtanH3 = N3.frac (13130860508413351501560399861882848529843368554589) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanH3_exact : hsum (-q11EdgeS003G008082P08AtanDown ^ 2) 3 3 = q11EdgeS003G008082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge8 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (-2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P08AtanH3 = N3.frac (13130860508413351501560399861882848529843368554589) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_750cb96691bdafdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P08AtanH4 = N3.frac (1206731548044750484360165) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_664e81138e7eeb8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2681887474296177089569 : Int) * (1206731548044750484360165 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-3236318223539251753251947509099806722860618885 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH4) = N3.frac (-3236318223539251753251947509099806722860618885) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-3236318223539251753251947509099806722860618885 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13130860508413351501560399861882848529843368554589 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH4)) = N3.frac (13130860508413351501560399861882848529843368554589) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13130860508413351501560399861882848529843368554589 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13130860508413351501560399861882848529843368554589 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH4)) = q11EdgeS003G008082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P08AtanDown ^ 2) 3 2 q11EdgeS003G008082P08AtanH4 q11EdgeS003G008082P08AtanH3 q11EdgeS003G008082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_73b6d2fdf03f038e : q11EdgeS003G008082P08AtanH2 = N3.frac (111135287629416992268471180977155026113527572618331364343380594759840135183) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanH2_exact : hsum (-q11EdgeS003G008082P08AtanDown ^ 2) 2 4 = q11EdgeS003G008082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge8 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (-2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P08AtanH2 = N3.frac (111135287629416992268471180977155026113527572618331364343380594759840135183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_73b6d2fdf03f038e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P08AtanH3 = N3.frac (13130860508413351501560399861882848529843368554589) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_750cb96691bdafdf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2681887474296177089569 : Int) * (13130860508413351501560399861882848529843368554589 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-35215490324244099055312313929768076720782576966526003656119184318982141 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH3) = N3.frac (-35215490324244099055312313929768076720782576966526003656119184318982141) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-35215490324244099055312313929768076720782576966526003656119184318982141 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111135287629416992268471180977155026113527572618331364343380594759840135183 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH3)) = N3.frac (111135287629416992268471180977155026113527572618331364343380594759840135183) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111135287629416992268471180977155026113527572618331364343380594759840135183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111135287629416992268471180977155026113527572618331364343380594759840135183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH3)) = q11EdgeS003G008082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P08AtanDown ^ 2) 2 3 q11EdgeS003G008082P08AtanH3 q11EdgeS003G008082P08AtanH2 q11EdgeS003G008082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cca3a1ee931ac71f : q11EdgeS003G008082P08AtanH1 = N3.frac (223980586435849922339951217028212003319130996295377787785787595489083534502891061690906802669134353) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanH1_exact : hsum (-q11EdgeS003G008082P08AtanDown ^ 2) 1 5 = q11EdgeS003G008082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge8 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (-2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P08AtanH1 = N3.frac (223980586435849922339951217028212003319130996295377787785787595489083534502891061690906802669134353) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cca3a1ee931ac71f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P08AtanH2 = N3.frac (111135287629416992268471180977155026113527572618331364343380594759840135183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_73b6d2fdf03f038e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2681887474296177089569 : Int) * (111135287629416992268471180977155026113527572618331364343380594759840135183 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-298052335845636311526062119590968714152978552070753058651773332249536704076196061504216459206127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH2) = N3.frac (-298052335845636311526062119590968714152978552070753058651773332249536704076196061504216459206127) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-298052335845636311526062119590968714152978552070753058651773332249536704076196061504216459206127 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223980586435849922339951217028212003319130996295377787785787595489083534502891061690906802669134353 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH2)) = N3.frac (223980586435849922339951217028212003319130996295377787785787595489083534502891061690906802669134353) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223980586435849922339951217028212003319130996295377787785787595489083534502891061690906802669134353 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223980586435849922339951217028212003319130996295377787785787595489083534502891061690906802669134353 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH2)) = q11EdgeS003G008082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P08AtanDown ^ 2) 1 4 q11EdgeS003G008082P08AtanH2 q11EdgeS003G008082P08AtanH1 q11EdgeS003G008082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7d4c4194e054d74d : q11EdgeS003G008082P08AtanH0 = N3.frac (812808020868128387612136623373308201711866445593168721262116143048503524613527646518842696201595798505888737235875284549583) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanH0_exact : hsum (-q11EdgeS003G008082P08AtanDown ^ 2) 0 6 = q11EdgeS003G008082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge8 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (-2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P08AtanH0 = N3.frac (812808020868128387612136623373308201711866445593168721262116143048503524613527646518842696201595798505888737235875284549583) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d4c4194e054d74d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P08AtanH1 = N3.frac (223980586435849922339951217028212003319130996295377787785787595489083534502891061690906802669134353) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cca3a1ee931ac71f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2681887474296177089569 : Int) * (223980586435849922339951217028212003319130996295377787785787595489083534502891061690906802669134353 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-600690729247818129477915807640538701990879148036685279541554261800476321777329789495590081647618396420761935540175863857 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH1) = N3.frac (-600690729247818129477915807640538701990879148036685279541554261800476321777329789495590081647618396420761935540175863857) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-600690729247818129477915807640538701990879148036685279541554261800476321777329789495590081647618396420761935540175863857 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812808020868128387612136623373308201711866445593168721262116143048503524613527646518842696201595798505888737235875284549583 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH1)) = N3.frac (812808020868128387612136623373308201711866445593168721262116143048503524613527646518842696201595798505888737235875284549583) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812808020868128387612136623373308201711866445593168721262116143048503524613527646518842696201595798505888737235875284549583 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812808020868128387612136623373308201711866445593168721262116143048503524613527646518842696201595798505888737235875284549583 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P08AtanDown ^ 2)) * q11EdgeS003G008082P08AtanH1)) = q11EdgeS003G008082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P08AtanDown ^ 2) 0 5 q11EdgeS003G008082P08AtanH1 q11EdgeS003G008082P08AtanH0 q11EdgeS003G008082P08AtanH1_exact hBridge33
theorem q11EdgeS003G008082P08AtanP0_exact : (q11EdgeS003G008082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62eec0cf32b86f92 : q11EdgeS003G008082P08AtanP1 = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanP1_exact : (q11EdgeS003G008082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G008082P08AtanP1 = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62eec0cf32b86f92
  have hBridge2 : q11EdgeS003G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge10 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2681887474296177089569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P08AtanP0 * (q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2681887474296177089569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2681887474296177089569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P08AtanP0 * (q11EdgeS003G008082P08AtanDown ^ 2)) = q11EdgeS003G008082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08AtanDown ^ 2) 0 q11EdgeS003G008082P08AtanP0 q11EdgeS003G008082P08AtanP1 q11EdgeS003G008082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_56cdf3c310b2d099 : q11EdgeS003G008082P08AtanP2 = N3.frac (7192520424786727929289475185797563448605761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanP2_exact : (q11EdgeS003G008082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G008082P08AtanP2 = N3.frac (7192520424786727929289475185797563448605761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56cdf3c310b2d099
  have hBridge2 : q11EdgeS003G008082P08AtanP1 = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62eec0cf32b86f92
  have hBridge3 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge10 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2681887474296177089569 : Int) * (2681887474296177089569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7192520424786727929289475185797563448605761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P08AtanP1 * (q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (7192520424786727929289475185797563448605761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7192520424786727929289475185797563448605761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7192520424786727929289475185797563448605761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P08AtanP1 * (q11EdgeS003G008082P08AtanDown ^ 2)) = q11EdgeS003G008082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08AtanDown ^ 2) 1 q11EdgeS003G008082P08AtanP1 q11EdgeS003G008082P08AtanP2 q11EdgeS003G008082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c9e7661ebca042a : q11EdgeS003G008082P08AtanP3 = N3.frac (19289530435854944521086321866459910903169001056357383003866407009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanP3_exact : (q11EdgeS003G008082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G008082P08AtanP3 = N3.frac (19289530435854944521086321866459910903169001056357383003866407009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c9e7661ebca042a
  have hBridge2 : q11EdgeS003G008082P08AtanP2 = N3.frac (7192520424786727929289475185797563448605761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56cdf3c310b2d099
  have hBridge3 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge10 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7192520424786727929289475185797563448605761 : Int) * (2681887474296177089569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (19289530435854944521086321866459910903169001056357383003866407009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P08AtanP2 * (q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (19289530435854944521086321866459910903169001056357383003866407009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19289530435854944521086321866459910903169001056357383003866407009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (19289530435854944521086321866459910903169001056357383003866407009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P08AtanP2 * (q11EdgeS003G008082P08AtanDown ^ 2)) = q11EdgeS003G008082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08AtanDown ^ 2) 2 q11EdgeS003G008082P08AtanP2 q11EdgeS003G008082P08AtanP3 q11EdgeS003G008082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ad503d47d761fbc : q11EdgeS003G008082P08AtanP4 = N3.frac (51732350060974253175710496998904445134988231126653278457302826769633484368014802389121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanP4_exact : (q11EdgeS003G008082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G008082P08AtanP4 = N3.frac (51732350060974253175710496998904445134988231126653278457302826769633484368014802389121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ad503d47d761fbc
  have hBridge2 : q11EdgeS003G008082P08AtanP3 = N3.frac (19289530435854944521086321866459910903169001056357383003866407009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c9e7661ebca042a
  have hBridge3 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge10 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19289530435854944521086321866459910903169001056357383003866407009 : Int) * (2681887474296177089569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (51732350060974253175710496998904445134988231126653278457302826769633484368014802389121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P08AtanP3 * (q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (51732350060974253175710496998904445134988231126653278457302826769633484368014802389121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51732350060974253175710496998904445134988231126653278457302826769633484368014802389121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (51732350060974253175710496998904445134988231126653278457302826769633484368014802389121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P08AtanP3 * (q11EdgeS003G008082P08AtanDown ^ 2)) = q11EdgeS003G008082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08AtanDown ^ 2) 3 q11EdgeS003G008082P08AtanP3 q11EdgeS003G008082P08AtanP4 q11EdgeS003G008082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e309b5a82363b10 : q11EdgeS003G008082P08AtanP5 = N3.frac (138740341644431922706066736945901713695303203737605990661834156775128002763860332202935965256274525608178849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanP5_exact : (q11EdgeS003G008082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G008082P08AtanP5 = N3.frac (138740341644431922706066736945901713695303203737605990661834156775128002763860332202935965256274525608178849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e309b5a82363b10
  have hBridge2 : q11EdgeS003G008082P08AtanP4 = N3.frac (51732350060974253175710496998904445134988231126653278457302826769633484368014802389121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ad503d47d761fbc
  have hBridge3 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge10 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51732350060974253175710496998904445134988231126653278457302826769633484368014802389121 : Int) * (2681887474296177089569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (138740341644431922706066736945901713695303203737605990661834156775128002763860332202935965256274525608178849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P08AtanP4 * (q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (138740341644431922706066736945901713695303203737605990661834156775128002763860332202935965256274525608178849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138740341644431922706066736945901713695303203737605990661834156775128002763860332202935965256274525608178849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (138740341644431922706066736945901713695303203737605990661834156775128002763860332202935965256274525608178849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P08AtanP4 * (q11EdgeS003G008082P08AtanDown ^ 2)) = q11EdgeS003G008082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08AtanDown ^ 2) 4 q11EdgeS003G008082P08AtanP4 q11EdgeS003G008082P08AtanP5 q11EdgeS003G008082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1f86fc744199dc5 : q11EdgeS003G008082P08AtanP6 = N3.frac (372085984435774245945193139944704434402685808100559900051339579990449058000045079486564732411976910600346179295143997159244326081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanP6_exact : (q11EdgeS003G008082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G008082P08AtanP6 = N3.frac (372085984435774245945193139944704434402685808100559900051339579990449058000045079486564732411976910600346179295143997159244326081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b1f86fc744199dc5
  have hBridge2 : q11EdgeS003G008082P08AtanP5 = N3.frac (138740341644431922706066736945901713695303203737605990661834156775128002763860332202935965256274525608178849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e309b5a82363b10
  have hBridge3 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51786943087 : Int) * (-51786943087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2681887474296177089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P08AtanDown ^ 2) = (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanDown) := pow_two q11EdgeS003G008082P08AtanDown
  have hBridge10 : (q11EdgeS003G008082P08AtanDown ^ 2) = N3.frac (2681887474296177089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138740341644431922706066736945901713695303203737605990661834156775128002763860332202935965256274525608178849 : Int) * (2681887474296177089569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (372085984435774245945193139944704434402685808100559900051339579990449058000045079486564732411976910600346179295143997159244326081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P08AtanP5 * (q11EdgeS003G008082P08AtanDown ^ 2)) = N3.frac (372085984435774245945193139944704434402685808100559900051339579990449058000045079486564732411976910600346179295143997159244326081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372085984435774245945193139944704434402685808100559900051339579990449058000045079486564732411976910600346179295143997159244326081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (372085984435774245945193139944704434402685808100559900051339579990449058000045079486564732411976910600346179295143997159244326081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P08AtanP5 * (q11EdgeS003G008082P08AtanDown ^ 2)) = q11EdgeS003G008082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P08AtanDown ^ 2) 5 q11EdgeS003G008082P08AtanP5 q11EdgeS003G008082P08AtanP6 q11EdgeS003G008082P08AtanP5_exact hBridge19
def q11EdgeS003G008082P08AtanSeries : QI := ⟨((-661532616965842897255701317874166189621033999647174187861905445399528915105864495865338877349856078747328260978446557690434531171833439782397161981024725498453 : Rat) / (4095 * 2 ^ 520)), ((-661532616953059324802564039035799079592274658115415709455191074587592223776525938137074233896172583128058304863474587364017179568099007818040854321512913438123 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G008082P08AtanShifted : QI := ⟨((265293828501875304047904195475835651238586338703212503853384672193213102873952361488338071029242495029251075208883863642818135235460160990054065628955372957547766440167344059 : Rat) / (390529632568359375 * 2 ^ 520)), ((265293828503094440522632648659639396204293185446223671725950199953339553124655113181456113287476223166525992605761212230717284176393631342037929669365476919181686217641949253 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G008082P08AtanPositive : QI := ⟨((1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307 : Rat) / (390529632568359375 * 2 ^ 520)), ((1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G008082P08AtanValue : QI := ⟨((1509500636681 : Rat) / 1099511627776), ((1509500636683 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0431917686527f23 : q11EdgeS003G008082P08AtanSeries.lo = N3.frac (-661532616965842897255701317874166189621033999647174187861905445399528915105864495865338877349856078747328260978446557690434531171833439782397161981024725498453) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab5f175e78797bd9 : q11EdgeS003G008082P08AtanSeries.hi = N3.frac (-661532616953059324802564039035799079592274658115415709455191074587592223776525938137074233896172583128058304863474587364017179568099007818040854321512913438123) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanSeries_exact : atser q11EdgeS003G008082P08AtanRatio = q11EdgeS003G008082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082P08AtanRatio q11EdgeS003G008082P08AtanDown q11EdgeS003G008082P08AtanUp q11EdgeS003G008082P08AtanH0 q11EdgeS003G008082P08AtanP6 q11EdgeS003G008082P08AtanSeries
    q11EdgeS003G008082P08AtanDown_exact q11EdgeS003G008082P08AtanUp_exact q11EdgeS003G008082P08AtanH0_exact q11EdgeS003G008082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P08AtanDown = N3.frac (-51786943087) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P08AtanUp = N3.frac (-25893471543) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G008082P08AtanH0 = N3.frac (812808020868128387612136623373308201711866445593168721262116143048503524613527646518842696201595798505888737235875284549583) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d4c4194e054d74d
  have hBridge7 : q11EdgeS003G008082P08AtanP6 = N3.frac (372085984435774245945193139944704434402685808100559900051339579990449058000045079486564732411976910600346179295143997159244326081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b1f86fc744199dc5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-51786943087 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51786943086 rfl
  have hBridge11 : q11EdgeS003G008082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-51786943087 : Int) * (812808020868128387612136623373308201711866445593168721262116143048503524613527646518842696201595798505888737235875284549583 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-42092842717354873141478795145101865796962743590478410523989775509236802709679659900572360381297672695802779669588571055599185250582721 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanH0) = N3.frac (-42092842717354873141478795145101865796962743590478410523989775509236802709679659900572360381297672695802779669588571055599185250582721) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G008082P08AtanDown) = N3.frac (51786943087) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-51786943087) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (51786943087 : Int) * (372085984435774245945193139944704434402685808100559900051339579990449058000045079486564732411976910600346179295143997159244326081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19269195699445808681544057659539234871448414784046299116793131207075869370221096574805118978560432506418214589655519956355475590684416752047 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G008082P08AtanDown) * q11EdgeS003G008082P08AtanP6) = N3.frac (19269195699445808681544057659539234871448414784046299116793131207075869370221096574805118978560432506418214589655519956355475590684416752047) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19269195699445808681544057659539234871448414784046299116793131207075869370221096574805118978560432506418214589655519956355475590684416752047 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19269195699445808681544057659539234871448414784046299116793131207075869370221096574805118978560432506418214589655519956355475590684416752047 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G008082P08AtanDown) * q11EdgeS003G008082P08AtanP6) / (13 : Rat)) = N3.frac (19269195699445808681544057659539234871448414784046299116793131207075869370221096574805118978560432506418214589655519956355475590684416752047) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-42092842717354873141478795145101865796962743590478410523989775509236802709679659900572360381297672695802779669588571055599185250582721 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19269195699445808681544057659539234871448414784046299116793131207075869370221096574805118978560432506418214589655519956355475590684416752047 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-661532616965842897255701317874166189621033999647174187861905445399528915105864495865338877349856078747328260978446557690434531171833439782397161981024725498453 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanH0) - (((-q11EdgeS003G008082P08AtanDown) * q11EdgeS003G008082P08AtanP6) / (13 : Rat))) = N3.frac (-661532616965842897255701317874166189621033999647174187861905445399528915105864495865338877349856078747328260978446557690434531171833439782397161981024725498453) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-42092842717354873141478795145101865796962743590478410523989775509236802709679659900572360381297672695802779669588571055599185250582721 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19269195699445808681544057659539234871448414784046299116793131207075869370221096574805118978560432506418214589655519956355475590684416752047 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-661532616965842885116108027223306720248277674137456218849404131450360471526191835407541174110565236620103304485374078646959339688855867278447539849842171708843 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanH0) + (((-q11EdgeS003G008082P08AtanDown) * q11EdgeS003G008082P08AtanP6) / (13 : Rat))) = N3.frac (-661532616965842885116108027223306720248277674137456218849404131450360471526191835407541174110565236620103304485374078646959339688855867278447539849842171708843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-25893471543 : Int) * 1099511627776 - (-51786943087 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G008082P08AtanUp - q11EdgeS003G008082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-661532616965842885116108027223306720248277674137456218849404131450360471526191835407541174110565236620103304485374078646959339688855867278447539849842171708843 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-661532616953059324802564039035799079592274658115415709455191074587592223776525938137074233896172583128058304863474587364017179568099007818040854321512913438123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanH0) + (((-q11EdgeS003G008082P08AtanDown) * q11EdgeS003G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P08AtanUp - q11EdgeS003G008082P08AtanDown)) = N3.frac (-661532616953059324802564039035799079592274658115415709455191074587592223776525938137074233896172583128058304863474587364017179568099007818040854321512913438123) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G008082P08AtanSeries.lo = N3.frac (-661532616965842897255701317874166189621033999647174187861905445399528915105864495865338877349856078747328260978446557690434531171833439782397161981024725498453) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0431917686527f23
  have hBridge53 : q11EdgeS003G008082P08AtanSeries.hi = N3.frac (-661532616953059324802564039035799079592274658115415709455191074587592223776525938137074233896172583128058304863474587364017179568099007818040854321512913438123) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab5f175e78797bd9
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-661532616965842897255701317874166189621033999647174187861905445399528915105864495865338877349856078747328260978446557690434531171833439782397161981024725498453 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-661532616965842897255701317874166189621033999647174187861905445399528915105864495865338877349856078747328260978446557690434531171833439782397161981024725498453 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanH0) - (((-q11EdgeS003G008082P08AtanDown) * q11EdgeS003G008082P08AtanP6) / (13 : Rat))) = q11EdgeS003G008082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-661532616953059324802564039035799079592274658115415709455191074587592223776525938137074233896172583128058304863474587364017179568099007818040854321512913438123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-661532616953059324802564039035799079592274658115415709455191074587592223776525938137074233896172583128058304863474587364017179568099007818040854321512913438123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G008082P08AtanDown * q11EdgeS003G008082P08AtanH0) + (((-q11EdgeS003G008082P08AtanDown) * q11EdgeS003G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P08AtanUp - q11EdgeS003G008082P08AtanDown)) = q11EdgeS003G008082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1027f71bdc5aeb57 : q11EdgeS003G008082P08AtanShifted.lo = N3.frac (265293828501875304047904195475835651238586338703212503853384672193213102873952361488338071029242495029251075208883863642818135235460160990054065628955372957547766440167344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_118b3a0a32a085b0 : q11EdgeS003G008082P08AtanShifted.hi = N3.frac (265293828503094440522632648659639396204293185446223671725950199953339553124655113181456113287476223166525992605761212230717284176393631342037929669365476919181686217641949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanShifted_exact : atanS q11EdgeS003G008082P08AtanReduced = q11EdgeS003G008082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082P08AtanReduced q11EdgeS003G008082P08AtanRatio q11EdgeS003G008082P08AtanIndex q11EdgeS003G008082P08AtanSeries q11EdgeS003G008082P08AtanShifted
    q11EdgeS003G008082P08AtanIndex_exact q11EdgeS003G008082P08AtanRatio_exact q11EdgeS003G008082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G008082P08AtanSeries.lo = N3.frac (-661532616965842897255701317874166189621033999647174187861905445399528915105864495865338877349856078747328260978446557690434531171833439782397161981024725498453) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0431917686527f23
  have hBridge9 : q11EdgeS003G008082P08AtanSeries.hi = N3.frac (-661532616953059324802564039035799079592274658115415709455191074587592223776525938137074233896172583128058304863474587364017179568099007818040854321512913438123) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab5f175e78797bd9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-661532616965842897255701317874166189621033999647174187861905445399528915105864495865338877349856078747328260978446557690434531171833439782397161981024725498453 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (265293828501875304047904195475835651238586338703212503853384672193213102873952361488338071029242495029251075208883863642818135235460160990054065628955372957547766440167344059 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G008082P08AtanSeries.lo) = N3.frac (265293828501875304047904195475835651238586338703212503853384672193213102873952361488338071029242495029251075208883863642818135235460160990054065628955372957547766440167344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-661532616953059324802564039035799079592274658115415709455191074587592223776525938137074233896172583128058304863474587364017179568099007818040854321512913438123 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (265293828503094440522632648659639396204293185446223671725950199953339553124655113181456113287476223166525992605761212230717284176393631342037929669365476919181686217641949253 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G008082P08AtanSeries.hi) = N3.frac (265293828503094440522632648659639396204293185446223671725950199953339553124655113181456113287476223166525992605761212230717284176393631342037929669365476919181686217641949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G008082P08AtanShifted.lo = N3.frac (265293828501875304047904195475835651238586338703212503853384672193213102873952361488338071029242495029251075208883863642818135235460160990054065628955372957547766440167344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1027f71bdc5aeb57
  have hBridge21 : q11EdgeS003G008082P08AtanShifted.hi = N3.frac (265293828503094440522632648659639396204293185446223671725950199953339553124655113181456113287476223166525992605761212230717284176393631342037929669365476919181686217641949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_118b3a0a32a085b0
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (265293828501875304047904195475835651238586338703212503853384672193213102873952361488338071029242495029251075208883863642818135235460160990054065628955372957547766440167344059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (265293828501875304047904195475835651238586338703212503853384672193213102873952361488338071029242495029251075208883863642818135235460160990054065628955372957547766440167344059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G008082P08AtanSeries.lo) = q11EdgeS003G008082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (265293828503094440522632648659639396204293185446223671725950199953339553124655113181456113287476223166525992605761212230717284176393631342037929669365476919181686217641949253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (265293828503094440522632648659639396204293185446223671725950199953339553124655113181456113287476223166525992605761212230717284176393631342037929669365476919181686217641949253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G008082P08AtanSeries.hi) = q11EdgeS003G008082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G008082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6f2620a3094e9d49 : q11EdgeS003G008082P08AtanPositive.lo = N3.frac (1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53fe08958d08a13c : q11EdgeS003G008082P08AtanPositive.hi = N3.frac (1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P08AtanPositive_exact : atanP q11EdgeS003G008082P08AtanMagnitude = q11EdgeS003G008082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082P08AtanMagnitude q11EdgeS003G008082P08AtanReduced q11EdgeS003G008082P08AtanShifted q11EdgeS003G008082P08AtanPositive
    q11EdgeS003G008082P08AtanReduced_exact q11EdgeS003G008082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P08AtanMagnitude = N3.frac (3263961874523777) (654550700000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (654550700000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654550699999999 rfl
  have hInt7 : (1 : Int) * 654550700000000 < (3263961874523777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2609411174523776 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082P08AtanShifted.lo = N3.frac (265293828501875304047904195475835651238586338703212503853384672193213102873952361488338071029242495029251075208883863642818135235460160990054065628955372957547766440167344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1027f71bdc5aeb57
  have hBridge24 : q11EdgeS003G008082P08AtanShifted.hi = N3.frac (265293828503094440522632648659639396204293185446223671725950199953339553124655113181456113287476223166525992605761212230717284176393631342037929669365476919181686217641949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_118b3a0a32a085b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (265293828503094440522632648659639396204293185446223671725950199953339553124655113181456113287476223166525992605761212230717284176393631342037929669365476919181686217641949253 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P08AtanShifted.hi) = N3.frac (1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (265293828501875304047904195475835651238586338703212503853384672193213102873952361488338071029242495029251075208883863642818135235460160990054065628955372957547766440167344059 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P08AtanShifted.lo) = N3.frac (1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082P08AtanPositive.lo = N3.frac (1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f2620a3094e9d49
  have hBridge46 : q11EdgeS003G008082P08AtanPositive.hi = N3.frac (1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53fe08958d08a13c
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P08AtanShifted.hi) = q11EdgeS003G008082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P08AtanShifted.lo) = q11EdgeS003G008082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082P08AtanValue_exact : atanI q11EdgeS003G008082P08AtanArgument = q11EdgeS003G008082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082P08AtanArgument q11EdgeS003G008082P08AtanMagnitude q11EdgeS003G008082P08AtanPositive q11EdgeS003G008082P08AtanValue
    q11EdgeS003G008082P08AtanMagnitude_exact q11EdgeS003G008082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P08AtanArgument = N3.frac (3263961874523777) (654550700000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (654550700000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654550699999999 rfl
  have hInt7 : (0 : Int) * 654550700000000 ≤ (3263961874523777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3263961874523777 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P08AtanPositive.lo = N3.frac (1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f2620a3094e9d49
  have hBridge10 : q11EdgeS003G008082P08AtanPositive.hi = N3.frac (1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53fe08958d08a13c
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1509500636681 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 195429774848570768969324302697644671387519854938866647803010525403146909130892912933645768519618838357769385885080118102229272469504735705730886784342538770268836105899999232 rfl
  have hInt13 : (1840285533175132553111273590237215008971109797638496924445666375198716551801226855237508063776149899695899173394043614533849008138127468240426049601417699821135124667098597307 : Int) * 1099511627776 < ((1509500636681 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1145023679084899326801076878153257181445195062915768383490397289832219880496821317291053334287838913995518711265155730976045194086035332749607145263506933229731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS003G008082P08AtanPositive.lo) = N3.frac (1509500636681) 1099511627776 := root129_rdn_cert (1509500636681 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1509500636683 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195431058094097316367344143459505254980816361224113857049290737929683549463927300113765160174946537699208678050382988812488495756193829006878167080586401783028829858494939135 rfl
  have hInt17 : (1840285533176351689592704310690686104415668650285762601582395477548116177208396646006802939982522198984297586304958251883514597564812117837801285974605504125045734604812449861 : Int) * 1099511627776 ≤ (1509500636683 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1145022395839372779403057037391396597851898556630521174244117077305683240163786930110933942632511214654079419099852860265785970799346239448459864967263070216971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS003G008082P08AtanPositive.hi) = N3.frac (1509500636683) 1099511627776 := root129_rup_cert (1509500636683 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082P08AtanValue.lo = N3.frac (1509500636681) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082P08AtanValue.hi = N3.frac (1509500636683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1509500636681 : Int) * 1099511627776 = (1509500636681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082P08AtanPositive.lo) = q11EdgeS003G008082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1509500636683 : Int) * 1099511627776 = (1509500636683 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082P08AtanPositive.hi) = q11EdgeS003G008082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082P08 : EV := ⟨⟨((-723549324911 : Rat) / 1099511627776), ((-723549324885 : Rat) / 1099511627776)⟩, ⟨((314186245597 : Rat) / 2199023255552), ((314186245641 : Rat) / 2199023255552)⟩, ⟨((1509500636681 : Rat) / 1099511627776), ((1509500636683 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G008082P08AtU_exact : edge q11EdgeS003G008082P08U q11EdgeS003G008082Y = q11EdgeS003G008082P08 := by
  refine q11Edge082_exact q11EdgeS003G008082P08U q11EdgeS003G008082Y q11EdgeS003G008082P08LogArgument q11EdgeS003G008082P08AtanArgument q11EdgeS003G008082P08LogValue q11EdgeS003G008082P08AtanValue q11EdgeS003G008082P08
    q11EdgeS003G008082P08LogArgument_exact q11EdgeS003G008082P08AtanArgument_exact q11EdgeS003G008082P08LogValue_exact q11EdgeS003G008082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P08U = N3.frac (22847733121666439) (20200162032805000) := rfl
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
  have hInt17 : 0 < (20200162032805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20200162032804999 rfl
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (22847733121666439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22847733121666439 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082P08LogValue.lo = N3.frac (314186245597) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G008082P08LogValue.hi = N3.frac (314186245641) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (314186245597 : Int) * (2199023255552 : Int) = (314186245597 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.lo) = N3.frac (314186245597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (314186245641 : Int) * (2199023255552 : Int) = (314186245641 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.hi) = N3.frac (314186245641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082P08AtanValue.lo = N3.frac (1509500636681) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082P08AtanValue.hi = N3.frac (1509500636683) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((314186245597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884837009955 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1884837009955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8884125215211351464476672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22847733121666439 : Int) * (-1884837009955 : Int) * (8884125215211351464476672000 : Int) = (-8612850596258317822326480049 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.lo) - (1 : Rat))) = N3.frac (-8612850596258317822326480049) (8884125215211351464476672000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1509500636681 : Int) * (138814456487677366632448 : Int) = (43226955554562247418125 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082P08AtanValue.lo) = N3.frac (43226955554562247418125) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8884125215211351464476672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8884125215211351464476672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8612850596258317822326480049 : Int) * 138814456487677366632448 + (43226955554562247418125 : Int) * 8884125215211351464476672000) * (8884125215211351464476672000 : Int) = (-5846325440766333987566480049 : Int) * 8884125215211351464476672000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P08AtanValue.lo)) = N3.frac (-5846325440766333987566480049) (8884125215211351464476672000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((314186245641 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884837009911 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1884837009911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22847733121666439 : Int) * (-1884837009911 : Int) * (44420626076056757322383360000 : Int) = (-43064252980286288854279076929 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.hi) - (1 : Rat))) = N3.frac (-43064252980286288854279076929) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (1509500636683 : Int) * (138814456487677366632448 : Int) = (43226955554619520604375 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082P08AtanValue.hi) = N3.frac (43226955554619520604375) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-43064252980286288854279076929 : Int) * 138814456487677366632448 + (43226955554619520604375 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (-29231627202808042260879076929 : Int) * 44420626076056757322383360000 * 138814456487677366632448 := rfl
  have hBridge77 : ((q11EdgeS003G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P08AtanValue.hi)) = N3.frac (-29231627202808042260879076929) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8884125215211351464476672000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-723549324911 : Int) * 8884125215211351464476672000 ≤ (-5846325440766333987566480049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5733388776753799817357950976 rfl
  have hInt80 : (-5846325440766333987566480049 : Int) * 1099511627776 < ((-723549324911 : Int)+1) * 8884125215211351464476672000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3150736438457551647118721023 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P08AtanValue.lo))) = N3.frac (-723549324911) 1099511627776 := root129_rdn_cert (-723549324911 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-723549324885 : Int)-1) * 44420626076056757322383360000 < (-29231627202808042260879076929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43641825305864065575179780095 rfl
  have hInt84 : (-29231627202808042260879076929 : Int) * 1099511627776 ≤ (-723549324885 : Int) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778800770192691747203579904 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P08AtanValue.hi))) = N3.frac (-723549324885) 1099511627776 := root129_rup_cert (-723549324885 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082P08.g.lo = N3.frac (-723549324911) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-723549324911 : Int) * 1099511627776 = (-723549324911 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P08AtanValue.lo))) = q11EdgeS003G008082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082P08.g.hi = N3.frac (-723549324885) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-723549324885 : Int) * 1099511627776 = (-723549324885 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P08AtanValue.hi))) = q11EdgeS003G008082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082P08.l.lo = N3.frac (314186245597) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (314186245597 : Int) * 2199023255552 = (314186245597 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.lo) = q11EdgeS003G008082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082P08.l.hi = N3.frac (314186245641) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (314186245641 : Int) * 2199023255552 = (314186245641 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P08LogValue.hi) = q11EdgeS003G008082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082P08.a.lo = N3.frac (1509500636681) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1509500636681 : Int) * 1099511627776 = (1509500636681 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082P08AtanValue.lo = q11EdgeS003G008082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082P08.a.hi = N3.frac (1509500636683) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1509500636683 : Int) * 1099511627776 = (1509500636683 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G008082P08AtanValue.hi = q11EdgeS003G008082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082P08_exact : edge (q11EdgeS003G008082X - pinnedEdge 8) q11EdgeS003G008082Y = q11EdgeS003G008082P08 := by
  rw [q11EdgeS003G008082P08U_exact]
  exact q11EdgeS003G008082P08AtU_exact

end Li2Lean.P0.Q11Data
end
