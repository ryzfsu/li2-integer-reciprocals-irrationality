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
def q11EdgeS003G008082P04U : Rat := ((32947814138068939 : Rat) / 20200162032805000)
def q11EdgeS003G008082P04LogArgument : Rat := ((1106551850801389471761723916585721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082P04AtanArgument : Rat := ((326215981565039 : Rat) / 45364900000000)
theorem q11EdgeS003G008082P04U_exact : q11EdgeS003G008082X - pinnedEdge 4 = q11EdgeS003G008082P04U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 32 - (24 : Int) * 20200162032805000) * (20200162032805000 : Int) = (32947814138068939 : Int) * 20200162032805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G008082X - pinnedEdge 4) = N3.frac (32947814138068939) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082P04U = N3.frac (32947814138068939) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32947814138068939 : Int) * 20200162032805000 = (32947814138068939 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X - pinnedEdge 4) = q11EdgeS003G008082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082P04LogArgument_exact : q11EdgeS003G008082P04U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082P04LogArgument := by
  have hBridge1 : q11EdgeS003G008082P04U = N3.frac (32947814138068939) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32947814138068939 : Int) * (32947814138068939 : Int) * (408046546151576629896168025000000 : Int) = (1085558456476735461761723916585721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082P04U * q11EdgeS003G008082P04U) = N3.frac (1085558456476735461761723916585721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04U ^ 2) = (q11EdgeS003G008082P04U * q11EdgeS003G008082P04U) := pow_two q11EdgeS003G008082P04U
  have hBridge8 : (q11EdgeS003G008082P04U ^ 2) = N3.frac (1085558456476735461761723916585721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1085558456476735461761723916585721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (1106551850801389471761723916585721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082P04U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (1106551850801389471761723916585721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082P04LogArgument = N3.frac (1106551850801389471761723916585721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1106551850801389471761723916585721 : Int) * 408046546151576629896168025000000 = (1106551850801389471761723916585721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082P04U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082P04AtanArgument_exact : q11EdgeS003G008082P04U / q11EdgeS003G008082Y = q11EdgeS003G008082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G008082P04U = N3.frac (32947814138068939) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45364900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32947814138068939 : Int) * 4040032406561 * (45364900000000 : Int) = (326215981565039 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082P04U / q11EdgeS003G008082Y) = N3.frac (326215981565039) (45364900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082P04AtanArgument = N3.frac (326215981565039) (45364900000000) := rfl
  have hInt10 : (45364900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45364900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (326215981565039 : Int) * 45364900000000 = (326215981565039 : Int) * 45364900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082P04U / q11EdgeS003G008082Y) = q11EdgeS003G008082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082P04LogK : Int := 2
def q11EdgeS003G008082P04LogDown : Rat := ((745421471011 : Rat) / 1099511627776)
def q11EdgeS003G008082P04LogUp : Rat := ((186355367753 : Rat) / 274877906944)
def q11EdgeS003G008082P04LogY : Rat := ((-354090156765 : Rat) / 1844933098787)
theorem q11EdgeS003G008082P04LogK_exact : logRed q11EdgeS003G008082P04LogArgument = q11EdgeS003G008082P04LogK := by
  have hBridge1 : q11EdgeS003G008082P04LogArgument = N3.frac (1106551850801389471761723916585721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12421494575259335510023129555319 : Int) * 1106551850801389471761723916585721 + (33684950752816286799826764920939 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082P04LogArgument.num = (1106551850801389471761723916585721 : Int) ∧ q11EdgeS003G008082P04LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (-12421494575259335510023129555319) (33684950752816286799826764920939) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 1106551850801389471761723916585721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1106551850801389471761723916585721 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1106551850801389471761723916585721 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 408046546151576629896168025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (408046546151576629896168025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 408046546151576629896168025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (816093092303153259792336050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1106551850801389471761723916585721 : Int) * 1 * (816093092303153259792336050000000 : Int) = (1106551850801389471761723916585721 : Int) * 408046546151576629896168025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082P04LogArgument / pow2z (1 : Int)) = N3.frac (1106551850801389471761723916585721) (816093092303153259792336050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (816093092303153259792336050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816093092303153259792336049999999 rfl
  have hInt41 : (4 : Int) * 816093092303153259792336050000000 < (1106551850801389471761723916585721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55283183191555376115827549757162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G008082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G008082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1106551850801389471761723916585721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G008082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G008082P04LogDown_exact : rdn (q11EdgeS003G008082P04LogArgument / pow2z q11EdgeS003G008082P04LogK) = q11EdgeS003G008082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P04LogArgument = N3.frac (1106551850801389471761723916585721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1632186184606306519584672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1106551850801389471761723916585721 : Int) * 1 * (1632186184606306519584672100000000 : Int) = (1106551850801389471761723916585721 : Int) * 408046546151576629896168025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P04LogArgument / pow2z q11EdgeS003G008082P04LogK) = N3.frac (1106551850801389471761723916585721) (1632186184606306519584672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1632186184606306519584672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (745421471011 : Int) * 1632186184606306519584672100000000 ≤ (1106551850801389471761723916585721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116618442915892386985647848586496 rfl
  have hInt18 : (1106551850801389471761723916585721 : Int) * 1099511627776 < ((745421471011 : Int)+1) * 1632186184606306519584672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1515567741690414132599024251413503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082P04LogArgument / pow2z q11EdgeS003G008082P04LogK)) = N3.frac (745421471011) 1099511627776 := root129_rdn_cert (745421471011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P04LogDown = N3.frac (745421471011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745421471011 : Int) * 1099511627776 = (745421471011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082P04LogArgument / pow2z q11EdgeS003G008082P04LogK)) = q11EdgeS003G008082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P04LogUp_exact : rup (q11EdgeS003G008082P04LogArgument / pow2z q11EdgeS003G008082P04LogK) = q11EdgeS003G008082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P04LogArgument = N3.frac (1106551850801389471761723916585721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1632186184606306519584672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1106551850801389471761723916585721 : Int) * 1 * (1632186184606306519584672100000000 : Int) = (1106551850801389471761723916585721 : Int) * 408046546151576629896168025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P04LogArgument / pow2z q11EdgeS003G008082P04LogK) = N3.frac (1106551850801389471761723916585721) (1632186184606306519584672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1632186184606306519584672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((745421471012 : Int)-1) * 1632186184606306519584672100000000 < (1106551850801389471761723916585721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116618442915892386985647848586495 rfl
  have hInt18 : (1106551850801389471761723916585721 : Int) * 1099511627776 ≤ (745421471012 : Int) * 1632186184606306519584672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1515567741690414132599024251413504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082P04LogArgument / pow2z q11EdgeS003G008082P04LogK)) = N3.frac (745421471012) 1099511627776 := root129_rup_cert (745421471012 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P04LogUp = N3.frac (186355367753) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745421471012 : Int) * 274877906944 = (186355367753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082P04LogArgument / pow2z q11EdgeS003G008082P04LogK)) = q11EdgeS003G008082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P04LogY_exact : logCoordinate q11EdgeS003G008082P04LogDown = q11EdgeS003G008082P04LogY := by
  have hBridge1 : q11EdgeS003G008082P04LogDown = N3.frac (745421471011) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745421471011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-354090156765 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082P04LogDown - (1 : Rat)) = N3.frac (-354090156765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((745421471011 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1844933098787 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082P04LogDown + (1 : Rat)) = N3.frac (1844933098787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-354090156765 : Int) * 1099511627776 * (1844933098787 : Int) = (-354090156765 : Int) * 1099511627776 * (1844933098787 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082P04LogDown - (1 : Rat)) / (q11EdgeS003G008082P04LogDown + (1 : Rat))) = N3.frac (-354090156765) (1844933098787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082P04LogDown = ((q11EdgeS003G008082P04LogDown - (1 : Rat)) / (q11EdgeS003G008082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082P04LogDown = N3.frac (-354090156765) (1844933098787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt23 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-354090156765 : Int) * 1844933098787 = (-354090156765 : Int) * 1844933098787 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082P04LogDown = q11EdgeS003G008082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082P04LogH0 : Rat := ((35621854269798044820758554486534558113885503007100315010348119250640213424105210563512496012808943053605851501135409094129148 : Rat) / 35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373)
def q11EdgeS003G008082P04LogH1 : Rat := ((10570218020666503529418587605077799233038074487461763293708992137980995889192112424593401741448483597 : Rat) / 31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751)
def q11EdgeS003G008082P04LogH2 : Rat := ((3118759898274417432830132685957168420978521310156320315572258673997887958368 : Rat) / 15182541032371574997865817927367883250542648367492611552192997253430485517465)
def q11EdgeS003G008082P04LogH3 : Rat := ((131204015539982332055136583476572473429308567370471 : Rat) / 892099332704037725425291436802693614532164662930397)
def q11EdgeS003G008082P04LogH4 : Rat := ((38569978081058585786972084 : Rat) / 336974035760980427786265531)
def q11EdgeS003G008082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P04LogP1 : Rat := ((125379839117862275265225 : Rat) / 3403778138999802300871369)
def q11EdgeS003G008082P04LogP2 : Rat := ((15720104057221027207746701528245668844094300625 : Rat) / 11585705619532957473055732945489527461456683934161)
def q11EdgeS003G008082P04LogP3 : Rat := ((1970984117610426410312066033510866719159489714870631480371332758265625 : Rat) / 39435171512653441552898228382773722728682203551928861174527265593325936409)
def q11EdgeS003G008082P04LogP4 : Rat := ((247121671569857000659461462071649981333509738252478852060118978036516339787073347607875390625 : Rat) / 134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921)
def q11EdgeS003G008082P04LogP5 : Rat := ((30984075423965870474275184805764032318445002368656297606474338008270717863076455435978978169581139449874922353515625 : Rat) / 456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849)
def q11EdgeS003G008082P04LogP6 : Rat := ((3884778391872551208017434733416690897869848979670963153445633539311550013537861948722649772141650073911559712502954671111157091758056640625 : Rat) / 1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281)
theorem q11EdgeS003G008082P04LogH6_exact : hsum (q11EdgeS003G008082P04LogY ^ 2) 6 0 = q11EdgeS003G008082P04LogH6 := by
  have hBridge1 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt2 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge6 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge8 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082P04LogH5_exact : hsum (q11EdgeS003G008082P04LogY ^ 2) 5 1 = q11EdgeS003G008082P04LogH5 := by
  have hBridge1 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt2 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge6 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge8 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125379839117862275265225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3403778138999802300871369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH6)) = q11EdgeS003G008082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 5 0 q11EdgeS003G008082P04LogH6 q11EdgeS003G008082P04LogH5 q11EdgeS003G008082P04LogH6_exact hBridge32
theorem q11EdgeS003G008082P04LogH4_exact : hsum (q11EdgeS003G008082P04LogY ^ 2) 4 2 = q11EdgeS003G008082P04LogH4 := by
  have hBridge1 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt2 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge6 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge8 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P04LogH4 = N3.frac (38569978081058585786972084) (336974035760980427786265531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37441559528997825309585059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125379839117862275265225 : Int) * (1 : Int) * (37441559528997825309585059 : Int) = (125379839117862275265225 : Int) * 3403778138999802300871369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH5) = N3.frac (125379839117862275265225) (37441559528997825309585059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37441559528997825309585059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336974035760980427786265531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37441559528997825309585059 + (125379839117862275265225 : Int) * 9) * (336974035760980427786265531 : Int) = (38569978081058585786972084 : Int) * 9 * 37441559528997825309585059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH5)) = N3.frac (38569978081058585786972084) (336974035760980427786265531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336974035760980427786265531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336974035760980427786265531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38569978081058585786972084 : Int) * 336974035760980427786265531 = (38569978081058585786972084 : Int) * 336974035760980427786265531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH5)) = q11EdgeS003G008082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 4 1 q11EdgeS003G008082P04LogH5 q11EdgeS003G008082P04LogH4 q11EdgeS003G008082P04LogH5_exact hBridge32
theorem q11EdgeS003G008082P04LogH3_exact : hsum (q11EdgeS003G008082P04LogY ^ 2) 3 3 = q11EdgeS003G008082P04LogH3 := by
  have hBridge1 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt2 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge6 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge8 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P04LogH3 = N3.frac (131204015539982332055136583476572473429308567370471) (892099332704037725425291436802693614532164662930397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P04LogH4 = N3.frac (38569978081058585786972084) (336974035760980427786265531) := rfl
  have hInt19 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336974035760980427786265531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127442761814862532203613062400384802076023523275771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125379839117862275265225 : Int) * (38569978081058585786972084 : Int) * (127442761814862532203613062400384802076023523275771 : Int) = (537321960731399978789074439455381621897863442100 : Int) * 3403778138999802300871369 * 336974035760980427786265531 := rfl
  have hBridge23 : ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH4) = N3.frac (537321960731399978789074439455381621897863442100) (127442761814862532203613062400384802076023523275771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127442761814862532203613062400384802076023523275771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (892099332704037725425291436802693614532164662930397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127442761814862532203613062400384802076023523275771 + (537321960731399978789074439455381621897863442100 : Int) * 7) * (892099332704037725425291436802693614532164662930397 : Int) = (131204015539982332055136583476572473429308567370471 : Int) * 7 * 127442761814862532203613062400384802076023523275771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH4)) = N3.frac (131204015539982332055136583476572473429308567370471) (892099332704037725425291436802693614532164662930397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (892099332704037725425291436802693614532164662930397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (892099332704037725425291436802693614532164662930397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131204015539982332055136583476572473429308567370471 : Int) * 892099332704037725425291436802693614532164662930397 = (131204015539982332055136583476572473429308567370471 : Int) * 892099332704037725425291436802693614532164662930397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH4)) = q11EdgeS003G008082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 3 2 q11EdgeS003G008082P04LogH4 q11EdgeS003G008082P04LogH3 q11EdgeS003G008082P04LogH4_exact hBridge32
theorem q11EdgeS003G008082P04LogH2_exact : hsum (q11EdgeS003G008082P04LogY ^ 2) 2 4 = q11EdgeS003G008082P04LogH2 := by
  have hBridge1 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt2 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge6 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge8 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P04LogH2 = N3.frac (3118759898274417432830132685957168420978521310156320315572258673997887958368) (15182541032371574997865817927367883250542648367492611552192997253430485517465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P04LogH3 = N3.frac (131204015539982332055136583476572473429308567370471) (892099332704037725425291436802693614532164662930397) := rfl
  have hInt19 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (892099332704037725425291436802693614532164662930397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3036508206474314999573163585473576650108529673498522310438599450686097103493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125379839117862275265225 : Int) * (131204015539982332055136583476572473429308567370471 : Int) * (3036508206474314999573163585473576650108529673498522310438599450686097103493 : Int) = (16450338360020486651393820096718354173998327331559601026731844662358170975 : Int) * 3403778138999802300871369 * 892099332704037725425291436802693614532164662930397 := rfl
  have hBridge23 : ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH3) = N3.frac (16450338360020486651393820096718354173998327331559601026731844662358170975) (3036508206474314999573163585473576650108529673498522310438599450686097103493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3036508206474314999573163585473576650108529673498522310438599450686097103493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15182541032371574997865817927367883250542648367492611552192997253430485517465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3036508206474314999573163585473576650108529673498522310438599450686097103493 + (16450338360020486651393820096718354173998327331559601026731844662358170975 : Int) * 5) * (15182541032371574997865817927367883250542648367492611552192997253430485517465 : Int) = (3118759898274417432830132685957168420978521310156320315572258673997887958368 : Int) * 5 * 3036508206474314999573163585473576650108529673498522310438599450686097103493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH3)) = N3.frac (3118759898274417432830132685957168420978521310156320315572258673997887958368) (15182541032371574997865817927367883250542648367492611552192997253430485517465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15182541032371574997865817927367883250542648367492611552192997253430485517465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15182541032371574997865817927367883250542648367492611552192997253430485517465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3118759898274417432830132685957168420978521310156320315572258673997887958368 : Int) * 15182541032371574997865817927367883250542648367492611552192997253430485517465 = (3118759898274417432830132685957168420978521310156320315572258673997887958368 : Int) * 15182541032371574997865817927367883250542648367492611552192997253430485517465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH3)) = q11EdgeS003G008082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 2 3 q11EdgeS003G008082P04LogH3 q11EdgeS003G008082P04LogH2 q11EdgeS003G008082P04LogH3_exact hBridge32
theorem q11EdgeS003G008082P04LogH1_exact : hsum (q11EdgeS003G008082P04LogY ^ 2) 1 5 = q11EdgeS003G008082P04LogH1 := by
  have hBridge1 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt2 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge6 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge8 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P04LogH1 = N3.frac (10570218020666503529418587605077799233038074487461763293708992137980995889192112424593401741448483597) (31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P04LogH2 = N3.frac (3118759898274417432830132685957168420978521310156320315572258673997887958368) (15182541032371574997865817927367883250542648367492611552192997253430485517465) := rfl
  have hInt19 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15182541032371574997865817927367883250542648367492611552192997253430485517465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10335600252090771345520427690597719936202485134293876444786645047228706048113865262874533180873591917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125379839117862275265225 : Int) * (3118759898274417432830132685957168420978521310156320315572258673997887958368 : Int) * (10335600252090771345520427690597719936202485134293876444786645047228706048113865262874533180873591917 : Int) = (78205922858577394632719971493359765611863117722628949640782363584096613692749053906289520191630560 : Int) * 3403778138999802300871369 * 15182541032371574997865817927367883250542648367492611552192997253430485517465 := rfl
  have hBridge23 : ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH2) = N3.frac (78205922858577394632719971493359765611863117722628949640782363584096613692749053906289520191630560) (10335600252090771345520427690597719936202485134293876444786645047228706048113865262874533180873591917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10335600252090771345520427690597719936202485134293876444786645047228706048113865262874533180873591917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10335600252090771345520427690597719936202485134293876444786645047228706048113865262874533180873591917 + (78205922858577394632719971493359765611863117722628949640782363584096613692749053906289520191630560 : Int) * 3) * (31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751 : Int) = (10570218020666503529418587605077799233038074487461763293708992137980995889192112424593401741448483597 : Int) * 3 * 10335600252090771345520427690597719936202485134293876444786645047228706048113865262874533180873591917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH2)) = N3.frac (10570218020666503529418587605077799233038074487461763293708992137980995889192112424593401741448483597) (31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10570218020666503529418587605077799233038074487461763293708992137980995889192112424593401741448483597 : Int) * 31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751 = (10570218020666503529418587605077799233038074487461763293708992137980995889192112424593401741448483597 : Int) * 31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH2)) = q11EdgeS003G008082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 1 4 q11EdgeS003G008082P04LogH2 q11EdgeS003G008082P04LogH1 q11EdgeS003G008082P04LogH2_exact hBridge32
theorem q11EdgeS003G008082P04LogH0_exact : hsum (q11EdgeS003G008082P04LogY ^ 2) 0 6 = q11EdgeS003G008082P04LogH0 := by
  have hBridge1 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt2 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge6 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge8 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P04LogH0 = N3.frac (35621854269798044820758554486534558113885503007100315010348119250640213424105210563512496012808943053605851501135409094129148) (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P04LogH1 = N3.frac (10570218020666503529418587605077799233038074487461763293708992137980995889192112424593401741448483597) (31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751) := rfl
  have hInt19 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125379839117862275265225 : Int) * (10570218020666503529418587605077799233038074487461763293708992137980995889192112424593401741448483597 : Int) * (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 : Int) = (441764078290631610392223824778709203774651042421281774238522950119134740186696805975753422644817599078288643972759079004775 : Int) * 3403778138999802300871369 * 31006800756272314036561283071793159808607455402881629334359935141686118144341595788623599542620775751 := rfl
  have hBridge23 : ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH1) = N3.frac (441764078290631610392223824778709203774651042421281774238522950119134740186696805975753422644817599078288643972759079004775) (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 + (441764078290631610392223824778709203774651042421281774238522950119134740186696805975753422644817599078288643972759079004775 : Int) * 1) * (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 : Int) = (35621854269798044820758554486534558113885503007100315010348119250640213424105210563512496012808943053605851501135409094129148 : Int) * 1 * 35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH1)) = N3.frac (35621854269798044820758554486534558113885503007100315010348119250640213424105210563512496012808943053605851501135409094129148) (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35621854269798044820758554486534558113885503007100315010348119250640213424105210563512496012808943053605851501135409094129148 : Int) * 35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 = (35621854269798044820758554486534558113885503007100315010348119250640213424105210563512496012808943053605851501135409094129148 : Int) * 35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P04LogY ^ 2) * q11EdgeS003G008082P04LogH1)) = q11EdgeS003G008082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 0 5 q11EdgeS003G008082P04LogH1 q11EdgeS003G008082P04LogH0 q11EdgeS003G008082P04LogH1_exact hBridge32
theorem q11EdgeS003G008082P04LogP0_exact : (q11EdgeS003G008082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P04LogP0 := by
  have hBridge1 : q11EdgeS003G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082P04LogP1_exact : (q11EdgeS003G008082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P04LogP1 := by
  have hBridge1 : q11EdgeS003G008082P04LogP1 = N3.frac (125379839117862275265225) (3403778138999802300871369) := rfl
  have hBridge2 : q11EdgeS003G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt4 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge8 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge10 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (125379839117862275265225 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1 * 3403778138999802300871369 := rfl
  have hBridge15 : (q11EdgeS003G008082P04LogP0 * (q11EdgeS003G008082P04LogY ^ 2)) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125379839117862275265225 : Int) * 3403778138999802300871369 = (125379839117862275265225 : Int) * 3403778138999802300871369 := rfl
  have hBridge19 : (q11EdgeS003G008082P04LogP0 * (q11EdgeS003G008082P04LogY ^ 2)) = q11EdgeS003G008082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 0 q11EdgeS003G008082P04LogP0 q11EdgeS003G008082P04LogP1 q11EdgeS003G008082P04LogP0_exact hBridge19
theorem q11EdgeS003G008082P04LogP2_exact : (q11EdgeS003G008082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P04LogP2 := by
  have hBridge1 : q11EdgeS003G008082P04LogP2 = N3.frac (15720104057221027207746701528245668844094300625) (11585705619532957473055732945489527461456683934161) := rfl
  have hBridge2 : q11EdgeS003G008082P04LogP1 = N3.frac (125379839117862275265225) (3403778138999802300871369) := rfl
  have hBridge3 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt4 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge8 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge10 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge9.trans hBridge8
  have hInt11 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11585705619532957473055732945489527461456683934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125379839117862275265225 : Int) * (125379839117862275265225 : Int) * (11585705619532957473055732945489527461456683934161 : Int) = (15720104057221027207746701528245668844094300625 : Int) * 3403778138999802300871369 * 3403778138999802300871369 := rfl
  have hBridge15 : (q11EdgeS003G008082P04LogP1 * (q11EdgeS003G008082P04LogY ^ 2)) = N3.frac (15720104057221027207746701528245668844094300625) (11585705619532957473055732945489527461456683934161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11585705619532957473055732945489527461456683934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11585705619532957473055732945489527461456683934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15720104057221027207746701528245668844094300625 : Int) * 11585705619532957473055732945489527461456683934161 = (15720104057221027207746701528245668844094300625 : Int) * 11585705619532957473055732945489527461456683934161 := rfl
  have hBridge19 : (q11EdgeS003G008082P04LogP1 * (q11EdgeS003G008082P04LogY ^ 2)) = q11EdgeS003G008082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 1 q11EdgeS003G008082P04LogP1 q11EdgeS003G008082P04LogP2 q11EdgeS003G008082P04LogP1_exact hBridge19
theorem q11EdgeS003G008082P04LogP3_exact : (q11EdgeS003G008082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P04LogP3 := by
  have hBridge1 : q11EdgeS003G008082P04LogP3 = N3.frac (1970984117610426410312066033510866719159489714870631480371332758265625) (39435171512653441552898228382773722728682203551928861174527265593325936409) := rfl
  have hBridge2 : q11EdgeS003G008082P04LogP2 = N3.frac (15720104057221027207746701528245668844094300625) (11585705619532957473055732945489527461456683934161) := rfl
  have hBridge3 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt4 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge8 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge10 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge9.trans hBridge8
  have hInt11 : (11585705619532957473055732945489527461456683934161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39435171512653441552898228382773722728682203551928861174527265593325936409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15720104057221027207746701528245668844094300625 : Int) * (125379839117862275265225 : Int) * (39435171512653441552898228382773722728682203551928861174527265593325936409 : Int) = (1970984117610426410312066033510866719159489714870631480371332758265625 : Int) * 11585705619532957473055732945489527461456683934161 * 3403778138999802300871369 := rfl
  have hBridge15 : (q11EdgeS003G008082P04LogP2 * (q11EdgeS003G008082P04LogY ^ 2)) = N3.frac (1970984117610426410312066033510866719159489714870631480371332758265625) (39435171512653441552898228382773722728682203551928861174527265593325936409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39435171512653441552898228382773722728682203551928861174527265593325936409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39435171512653441552898228382773722728682203551928861174527265593325936409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1970984117610426410312066033510866719159489714870631480371332758265625 : Int) * 39435171512653441552898228382773722728682203551928861174527265593325936409 = (1970984117610426410312066033510866719159489714870631480371332758265625 : Int) * 39435171512653441552898228382773722728682203551928861174527265593325936409 := rfl
  have hBridge19 : (q11EdgeS003G008082P04LogP2 * (q11EdgeS003G008082P04LogY ^ 2)) = q11EdgeS003G008082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 2 q11EdgeS003G008082P04LogP2 q11EdgeS003G008082P04LogP3 q11EdgeS003G008082P04LogP2_exact hBridge19
theorem q11EdgeS003G008082P04LogP4_exact : (q11EdgeS003G008082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P04LogP4 := by
  have hBridge1 : q11EdgeS003G008082P04LogP4 = N3.frac (247121671569857000659461462071649981333509738252478852060118978036516339787073347607875390625) (134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921) := rfl
  have hBridge2 : q11EdgeS003G008082P04LogP3 = N3.frac (1970984117610426410312066033510866719159489714870631480371332758265625) (39435171512653441552898228382773722728682203551928861174527265593325936409) := rfl
  have hBridge3 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt4 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge8 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge10 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge9.trans hBridge8
  have hInt11 : (39435171512653441552898228382773722728682203551928861174527265593325936409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1970984117610426410312066033510866719159489714870631480371332758265625 : Int) * (125379839117862275265225 : Int) * (134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921 : Int) = (247121671569857000659461462071649981333509738252478852060118978036516339787073347607875390625 : Int) * 39435171512653441552898228382773722728682203551928861174527265593325936409 * 3403778138999802300871369 := rfl
  have hBridge15 : (q11EdgeS003G008082P04LogP3 * (q11EdgeS003G008082P04LogY ^ 2)) = N3.frac (247121671569857000659461462071649981333509738252478852060118978036516339787073347607875390625) (134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247121671569857000659461462071649981333509738252478852060118978036516339787073347607875390625 : Int) * 134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921 = (247121671569857000659461462071649981333509738252478852060118978036516339787073347607875390625 : Int) * 134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921 := rfl
  have hBridge19 : (q11EdgeS003G008082P04LogP3 * (q11EdgeS003G008082P04LogY ^ 2)) = q11EdgeS003G008082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 3 q11EdgeS003G008082P04LogP3 q11EdgeS003G008082P04LogP4 q11EdgeS003G008082P04LogP3_exact hBridge19
theorem q11EdgeS003G008082P04LogP5_exact : (q11EdgeS003G008082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P04LogP5 := by
  have hBridge1 : q11EdgeS003G008082P04LogP5 = N3.frac (30984075423965870474275184805764032318445002368656297606474338008270717863076455435978978169581139449874922353515625) (456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849) := rfl
  have hBridge2 : q11EdgeS003G008082P04LogP4 = N3.frac (247121671569857000659461462071649981333509738252478852060118978036516339787073347607875390625) (134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921) := rfl
  have hBridge3 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt4 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge8 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge10 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge9.trans hBridge8
  have hInt11 : (134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247121671569857000659461462071649981333509738252478852060118978036516339787073347607875390625 : Int) * (125379839117862275265225 : Int) * (456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849 : Int) = (30984075423965870474275184805764032318445002368656297606474338008270717863076455435978978169581139449874922353515625 : Int) * 134228574702477549941823736241528830340292014731089304477748636976996182443037211206162768582773921 * 3403778138999802300871369 := rfl
  have hBridge15 : (q11EdgeS003G008082P04LogP4 * (q11EdgeS003G008082P04LogY ^ 2)) = N3.frac (30984075423965870474275184805764032318445002368656297606474338008270717863076455435978978169581139449874922353515625) (456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30984075423965870474275184805764032318445002368656297606474338008270717863076455435978978169581139449874922353515625 : Int) * 456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849 = (30984075423965870474275184805764032318445002368656297606474338008270717863076455435978978169581139449874922353515625 : Int) * 456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849 := rfl
  have hBridge19 : (q11EdgeS003G008082P04LogP4 * (q11EdgeS003G008082P04LogY ^ 2)) = q11EdgeS003G008082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 4 q11EdgeS003G008082P04LogP4 q11EdgeS003G008082P04LogP5 q11EdgeS003G008082P04LogP4_exact hBridge19
theorem q11EdgeS003G008082P04LogP6_exact : (q11EdgeS003G008082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P04LogP6 := by
  have hBridge1 : q11EdgeS003G008082P04LogP6 = N3.frac (3884778391872551208017434733416690897869848979670963153445633539311550013537861948722649772141650073911559712502954671111157091758056640625) (1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281) := rfl
  have hBridge2 : q11EdgeS003G008082P04LogP5 = N3.frac (30984075423965870474275184805764032318445002368656297606474338008270717863076455435978978169581139449874922353515625) (456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849) := rfl
  have hBridge3 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hInt4 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge8 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge10 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge9.trans hBridge8
  have hInt11 : (456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30984075423965870474275184805764032318445002368656297606474338008270717863076455435978978169581139449874922353515625 : Int) * (125379839117862275265225 : Int) * (1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281 : Int) = (3884778391872551208017434733416690897869848979670963153445633539311550013537861948722649772141650073911559712502954671111157091758056640625 : Int) * 456884288201394976758004294308517518313127947593234197871553198708065956934006672175801851820313317591267050093021428767849 * 3403778138999802300871369 := rfl
  have hBridge15 : (q11EdgeS003G008082P04LogP5 * (q11EdgeS003G008082P04LogY ^ 2)) = N3.frac (3884778391872551208017434733416690897869848979670963153445633539311550013537861948722649772141650073911559712502954671111157091758056640625) (1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3884778391872551208017434733416690897869848979670963153445633539311550013537861948722649772141650073911559712502954671111157091758056640625 : Int) * 1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281 = (3884778391872551208017434733416690897869848979670963153445633539311550013537861948722649772141650073911559712502954671111157091758056640625 : Int) * 1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281 := rfl
  have hBridge19 : (q11EdgeS003G008082P04LogP5 * (q11EdgeS003G008082P04LogY ^ 2)) = q11EdgeS003G008082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04LogY ^ 2) 5 q11EdgeS003G008082P04LogP5 q11EdgeS003G008082P04LogP6 q11EdgeS003G008082P04LogP5_exact hBridge19
def q11EdgeS003G008082P04LogPositive : QI := ⟨((274224457855 : Rat) / 274877906944), ((1096897833611 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P04LogPositive_exact : logPos q11EdgeS003G008082P04LogArgument q11EdgeS003G008082P04LogK = q11EdgeS003G008082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082P04LogArgument q11EdgeS003G008082P04LogK q11EdgeS003G008082P04LogDown q11EdgeS003G008082P04LogUp q11EdgeS003G008082P04LogY q11EdgeS003G008082P04LogH0 q11EdgeS003G008082P04LogP6 q11EdgeS003G008082P04LogPositive
    q11EdgeS003G008082P04LogDown_exact q11EdgeS003G008082P04LogUp_exact q11EdgeS003G008082P04LogY_exact q11EdgeS003G008082P04LogH0_exact q11EdgeS003G008082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P04LogDown = N3.frac (745421471011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P04LogUp = N3.frac (186355367753) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G008082P04LogY = N3.frac (-354090156765) (1844933098787) := rfl
  have hBridge7 : q11EdgeS003G008082P04LogH0 = N3.frac (35621854269798044820758554486534558113885503007100315010348119250640213424105210563512496012808943053605851501135409094129148) (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373) := rfl
  have hBridge8 : q11EdgeS003G008082P04LogP6 = N3.frac (3884778391872551208017434733416690897869848979670963153445633539311550013537861948722649772141650073911559712502954671111157091758056640625) (1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (745421471011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745421471010 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1844933098787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1844933098786 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-354090156765 : Int) * 1 < (0 : Int) * 1844933098787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354090156764 rfl
  have hBridge16 : q11EdgeS003G008082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082P04LogY) = N3.frac (354090156765) (1844933098787) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-354090156765) (1844933098787))
  have hInt18 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-354090156765 : Int) * (35621854269798044820758554486534558113885503007100315010348119250640213424105210563512496012808943053605851501135409094129148 : Int) * (64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 : Int) = (-12613347962652774295472892884351815764135720483045029450095048142682107497954471438287473702211956093845253756558347581632596656475886220 : Int) * 1844933098787 * 35180090191507413210366330661755848910110851964679033236109596300521078683918513757536742590164125454527562857162650015124373 := rfl
  have hBridge22 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0) = N3.frac (-12613347962652774295472892884351815764135720483045029450095048142682107497954471438287473702211956093845253756558347581632596656475886220) (64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12613347962652774295472892884351815764135720483045029450095048142682107497954471438287473702211956093845253756558347581632596656475886220 : Int) * (64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 : Int) = (-25226695925305548590945785768703631528271440966090058900190096285364214995908942876574947404423912187690507513116695163265193312951772440 : Int) * 1 * 64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) = N3.frac (-25226695925305548590945785768703631528271440966090058900190096285364214995908942876574947404423912187690507513116695163265193312951772440) (64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2869115887601265679087552125086113670665465599168662605871021528050305344511868868621681625867763648867374171422183550424984297372178594177538393819931269164147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354090156765 : Int) * (3884778391872551208017434733416690897869848979670963153445633539311550013537861948722649772141650073911559712502954671111157091758056640625 : Int) * (2869115887601265679087552125086113670665465599168662605871021528050305344511868868621681625867763648867374171422183550424984297372178594177538393819931269164147 : Int) = (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125 : Int) * 1844933098787 * 1555132752232393525567645499774310332386417714741736323042145911903487630879840230997496779730239130448770330293571057438931520089049585616711815281 := rfl
  have hBridge32 : ((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) = N3.frac (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125) (2869115887601265679087552125086113670665465599168662605871021528050305344511868868621681625867763648867374171422183550424984297372178594177538393819931269164147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1844933098787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-354090156765 : Int) * (-354090156765 : Int) * (3403778138999802300871369 : Int) = (125379839117862275265225 : Int) * 1844933098787 * 1844933098787 := rfl
  have hBridge37 : (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) = N3.frac (125379839117862275265225) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082P04LogY ^ 2) = (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogY) := pow_two q11EdgeS003G008082P04LogY
  have hBridge39 : (q11EdgeS003G008082P04LogY ^ 2) = N3.frac (125379839117862275265225) (3403778138999802300871369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3403778138999802300871369 - (125379839117862275265225 : Int) * 1) * (3403778138999802300871369 : Int) = (3278398299881940025606144 : Int) * 1 * 3403778138999802300871369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2)) = N3.frac (3278398299881940025606144) (3403778138999802300871369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2869115887601265679087552125086113670665465599168662605871021528050305344511868868621681625867763648867374171422183550424984297372178594177538393819931269164147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3403778138999802300871369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2763430595050542763876197314252235255687854196219894280663304271526376238790106066575825349188020830956965488582585187939448852443706486629562313424801703657472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3278398299881940025606144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125 : Int) * 3403778138999802300871369 * (2763430595050542763876197314252235255687854196219894280663304271526376238790106066575825349188020830956965488582585187939448852443706486629562313424801703657472 : Int) = (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125 : Int) * 2869115887601265679087552125086113670665465599168662605871021528050305344511868868621681625867763648867374171422183550424984297372178594177538393819931269164147 * (3278398299881940025606144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))) = N3.frac (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125) (2763430595050542763876197314252235255687854196219894280663304271526376238790106066575825349188020830956965488582585187939448852443706486629562313424801703657472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2763430595050542763876197314252235255687854196219894280663304271526376238790106066575825349188020830956965488582585187939448852443706486629562313424801703657472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1381715297525271381938098657126117627843927098109947140331652135763188119395053033287912674594010415478482744291292593969724426221853243314781156712400851828736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125 : Int) * (1381715297525271381938098657126117627843927098109947140331652135763188119395053033287912674594010415478482744291292593969724426221853243314781156712400851828736 : Int) = (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125 : Int) * 1 * 2763430595050542763876197314252235255687854196219894280663304271526376238790106066575825349188020830956965488582585187939448852443706486629562313424801703657472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2)))) = N3.frac (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125) (1381715297525271381938098657126117627843927098109947140331652135763188119395053033287912674594010415478482744291292593969724426221853243314781156712400851828736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G008082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G008082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G008082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G008082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((186355367753 : Int) * 1099511627776 - (745421471011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G008082P04LogUp - q11EdgeS003G008082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (745421471011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (745421471011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (745421471011 : Int) = (1 : Int) * 1099511627776 * (745421471011 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082P04LogUp - q11EdgeS003G008082P04LogDown) / q11EdgeS003G008082P04LogDown) = N3.frac (1) (745421471011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1381715297525271381938098657126117627843927098109947140331652135763188119395053033287912674594010415478482744291292593969724426221853243314781156712400851828736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25226695925305548590945785768703631528271440966090058900190096285364214995908942876574947404423912187690507513116695163265193312951772440 : Int) * 1381715297525271381938098657126117627843927098109947140331652135763188119395053033287912674594010415478482744291292593969724426221853243314781156712400851828736 - (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125 : Int) * 64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551) * (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 : Int) = (-5907368374642635002254148486137093811196337694331986489041738584501640122715362373145252737222312377580675571482954763748870620879921743646084840423907132921615 : Int) * 64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 * 1381715297525271381938098657126117627843927098109947140331652135763188119395053033287912674594010415478482744291292593969724426221853243314781156712400851828736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))))) = N3.frac (-5907368374642635002254148486137093811196337694331986489041738584501640122715362373145252737222312377580675571482954763748870620879921743646084840423907132921615) (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5907368374642635002254148486137093811196337694331986489041738584501640122715362373145252737222312377580675571482954763748870620879921743646084840423907132921615 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096) * (7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 : Int) = (7230156425148724274671435589662765529756480771145339772548472421656088720167490178703707523441000668547056860384574879433892665960910674868200808114465433631297865914550254757 : Int) * 15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))))) + ((q11EdgeS003G008082P04LogK : Rat) * L2.lo)) = N3.frac (7230156425148724274671435589662765529756480771145339772548472421656088720167490178703707523441000668547056860384574879433892665960910674868200808114465433631297865914550254757) (7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1381715297525271381938098657126117627843927098109947140331652135763188119395053033287912674594010415478482744291292593969724426221853243314781156712400851828736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25226695925305548590945785768703631528271440966090058900190096285364214995908942876574947404423912187690507513116695163265193312951772440 : Int) * 1381715297525271381938098657126117627843927098109947140331652135763188119395053033287912674594010415478482744291292593969724426221853243314781156712400851828736 + (1375561789775436259147383589608672064094283429778566641122103129839568534468759409686131449323828404457118015345829550019438631361151765330655517578125 : Int) * 64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551) * (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 : Int) = (-5907368344380275627194550784894654839805552284257751033913272479815371266244854614832545724127420492456450673426358426140620520452271853700746003149485746202865 : Int) * 64904912812623916124883614339243910680152590730871915860143042127067944999133635290491753682881460721741361401168011350880161896100435551 * 1381715297525271381938098657126117627843927098109947140331652135763188119395053033287912674594010415478482744291292593969724426221853243314781156712400851828736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))))) = N3.frac (-5907368344380275627194550784894654839805552284257751033913272479815371266244854614832545724127420492456450673426358426140620520452271853700746003149485746202865) (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745421471011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5907368344380275627194550784894654839805552284257751033913272479815371266244854614832545724127420492456450673426358426140620520452271853700746003149485746202865 : Int) * 745421471011 + (1 : Int) * 15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096) * (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 : Int) = (-5907368344359885996812474361894603846405354487998028026390254048460185669842188038365074677770848804825773576916582868407059224364252684701692345869639292070129 : Int) * 15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 * 745421471011 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))))) + ((q11EdgeS003G008082P04LogUp - q11EdgeS003G008082P04LogDown) / q11EdgeS003G008082P04LogDown)) = N3.frac (-5907368344359885996812474361894603846405354487998028026390254048460185669842188038365074677770848804825773576916582868407059224364252684701692345869639292070129) (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5907368344359885996812474361894603846405354487998028026390254048460185669842188038365074677770848804825773576916582868407059224364252684701692345869639292070129 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096) * (7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 : Int) = (7230156439588664253019248175869223590590231198768484423229038700209037333315450212963011664522884451643006068361602831858103222415606136146985765967376721036507972500850541403 : Int) * 15198868272777985201319085228387293906283198079209418543648173493395069313345583366167039420534114570263310187204218533666968688440385676462592723836409370116096 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))))) + ((q11EdgeS003G008082P04LogUp - q11EdgeS003G008082P04LogDown) / q11EdgeS003G008082P04LogDown)) + ((q11EdgeS003G008082P04LogK : Rat) * L2.hi)) = N3.frac (7230156439588664253019248175869223590590231198768484423229038700209037333315450212963011664522884451643006068361602831858103222415606136146985765967376721036507972500850541403) (7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1096897831420 : Int) * 7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 ≤ (7230156425148724274671435589662765529756480771145339772548472421656088720167490178703707523441000668547056860384574879433892665960910674868200808114465433631297865914550254757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1070674726577708222568048181261389934695254560367750708903950643208342424329955887791072377275065424262129492226177431673776145490652992074547198649215011222137530824557330432 rfl
  have hInt115 : (7230156425148724274671435589662765529756480771145339772548472421656088720167490178703707523441000668547056860384574879433892665960910674868200808114465433631297865914550254757 : Int) * 1099511627776 < ((1096897831420 : Int)+1) * 7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6176710428517385123703030514220527401903713029587301926121156498951629439104637010657413674539068491764610671197464981306765412031350981153236349627881436777862469175442669567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))))) + ((q11EdgeS003G008082P04LogK : Rat) * L2.lo))) = N3.frac (1096897831420) 1099511627776 := root129_rdn_cert (1096897831420 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1096897833611 : Int)-1) * 7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 < (7230156439588664253019248175869223590590231198768484423229038700209037333315450212963011664522884451643006068361602831858103222415606136146985765967376721036507972500850541403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6179095649264891637748732346655787177816082120498815145126476759665214304811730919606210960605815780341139579045327203552715401297979167546620067234325487211624322503412809727 rfl
  have hInt119 : (7230156439588664253019248175869223590590231198768484423229038700209037333315450212963011664522884451643006068361602831858103222415606136146985765967376721036507972500850541403 : Int) * 1099511627776 ≤ (1096897833611 : Int) * 7247385155095093346271078695481917336598967589955052635025107142159971863434592898448486051814133916026740163423642412980541557522003973227783548277096448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1068289505830201708522346348826130158782885469456237489898630382494757558622861978842275091208318135685600584378315209427826156224024805681163481042770960788375677496587190272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))))) + ((q11EdgeS003G008082P04LogUp - q11EdgeS003G008082P04LogDown) / q11EdgeS003G008082P04LogDown)) + ((q11EdgeS003G008082P04LogK : Rat) * L2.hi))) = N3.frac (1096897833611) 1099511627776 := root129_rup_cert (1096897833611 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082P04LogPositive.lo = N3.frac (274224457855) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G008082P04LogPositive.hi = N3.frac (1096897833611) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1096897831420 : Int) * 274877906944 = (274224457855 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))))) + ((q11EdgeS003G008082P04LogK : Rat) * L2.lo))) = q11EdgeS003G008082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1096897833611 : Int) * 1099511627776 = (1096897833611 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082P04LogY * q11EdgeS003G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P04LogY) * q11EdgeS003G008082P04LogP6) / ((1 : Rat) - (q11EdgeS003G008082P04LogY ^ 2))))) + ((q11EdgeS003G008082P04LogUp - q11EdgeS003G008082P04LogDown) / q11EdgeS003G008082P04LogDown)) + ((q11EdgeS003G008082P04LogK : Rat) * L2.hi))) = q11EdgeS003G008082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082P04LogValue : QI := ⟨((274224457855 : Rat) / 274877906944), ((1096897833611 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P04LogValue_exact : logI q11EdgeS003G008082P04LogArgument = q11EdgeS003G008082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082P04LogArgument q11EdgeS003G008082P04LogK q11EdgeS003G008082P04LogPositive q11EdgeS003G008082P04LogValue q11EdgeS003G008082P04LogK_exact q11EdgeS003G008082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P04LogArgument = N3.frac (1106551850801389471761723916585721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (1106551850801389471761723916585721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106551850801389471761723916585720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P04LogPositive.lo = N3.frac (274224457855) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G008082P04LogPositive.hi = N3.frac (1096897833611) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G008082P04LogValue.lo = N3.frac (274224457855) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G008082P04LogValue.hi = N3.frac (1096897833611) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274224457855 : Int) * 274877906944 = (274224457855 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G008082P04LogPositive.lo = q11EdgeS003G008082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1096897833611 : Int) * 1099511627776 = (1096897833611 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G008082P04LogPositive.hi = q11EdgeS003G008082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082P04AtanMagnitude : Rat := ((326215981565039 : Rat) / 45364900000000)
def q11EdgeS003G008082P04AtanReduced : Rat := ((45364900000000 : Rat) / 326215981565039)
def q11EdgeS003G008082P04AtanRatio : Rat := ((-144756381565039 : Rat) / 1350228826260156)
def q11EdgeS003G008082P04AtanDown : Rat := ((-117877297263 : Rat) / 1099511627776)
def q11EdgeS003G008082P04AtanUp : Rat := ((-58938648631 : Rat) / 549755813888)
def q11EdgeS003G008082P04AtanIndex : Nat := 1
theorem q11EdgeS003G008082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082P04AtanArgument = q11EdgeS003G008082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082P04AtanArgument = N3.frac (326215981565039) (45364900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (45364900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45364899999999 rfl
  have hInt5 : (0 : Int) * 45364900000000 ≤ (326215981565039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326215981565039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082P04AtanMagnitude = N3.frac (326215981565039) (45364900000000) := rfl
  have hInt8 : (45364900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45364900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (326215981565039 : Int) * 45364900000000 = (326215981565039 : Int) * 45364900000000 := rfl
  have hBridge11 : q11EdgeS003G008082P04AtanArgument = q11EdgeS003G008082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082P04AtanMagnitude = q11EdgeS003G008082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G008082P04AtanMagnitude = N3.frac (326215981565039) (45364900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (45364900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45364899999999 rfl
  have hInt5 : (1 : Int) * 45364900000000 < (326215981565039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280851081565038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (45364900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 45364900000000 * (326215981565039 : Int) = (45364900000000 : Int) * 1 * (326215981565039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082P04AtanMagnitude) = N3.frac (45364900000000) (326215981565039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082P04AtanReduced = N3.frac (45364900000000) (326215981565039) := rfl
  have hInt14 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (45364900000000 : Int) * 326215981565039 = (45364900000000 : Int) * 326215981565039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082P04AtanMagnitude) = q11EdgeS003G008082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082P04AtanIndex_exact : atIdx q11EdgeS003G008082P04AtanReduced = q11EdgeS003G008082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G008082P04AtanReduced = N3.frac (45364900000000) (326215981565039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (326215981565039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326215981565038 rfl
  have hInt12 : (1 : Int) * 326215981565039 ≤ (45364900000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36703218434961 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G008082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (326215981565039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326215981565038 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (45364900000000 : Int) * 8 < (3 : Int) * 326215981565039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615728744695116 rfl
  have hBridge25 : q11EdgeS003G008082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G008082P04AtanIndex]
theorem q11EdgeS003G008082P04AtanRatio_exact : (q11EdgeS003G008082P04AtanReduced - (q11EdgeS003G008082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082P04AtanReduced * ((q11EdgeS003G008082P04AtanIndex : Rat) / 4)) = q11EdgeS003G008082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G008082P04AtanReduced = N3.frac (45364900000000) (326215981565039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G008082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G008082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G008082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1304863926260156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((45364900000000 : Int) * 4 - (1 : Int) * 326215981565039) * (1304863926260156 : Int) = (-144756381565039 : Int) * 326215981565039 * 4 := rfl
  have hBridge16 : (q11EdgeS003G008082P04AtanReduced - ((q11EdgeS003G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-144756381565039) (1304863926260156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45364900000000 : Int) * (1 : Int) * (326215981565039 : Int) = (11341225000000 : Int) * 326215981565039 * 4 := rfl
  have hBridge22 : (q11EdgeS003G008082P04AtanReduced * ((q11EdgeS003G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (11341225000000) (326215981565039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 326215981565039 + (11341225000000 : Int) * 1) * (326215981565039 : Int) = (337557206565039 : Int) * 1 * 326215981565039 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082P04AtanReduced * ((q11EdgeS003G008082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (337557206565039) (326215981565039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1304863926260156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (326215981565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1350228826260156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337557206565039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-144756381565039 : Int) * 326215981565039 * (1350228826260156 : Int) = (-144756381565039 : Int) * 1304863926260156 * (337557206565039 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P04AtanReduced - ((q11EdgeS003G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P04AtanReduced * ((q11EdgeS003G008082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-144756381565039) (1350228826260156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082P04AtanRatio = N3.frac (-144756381565039) (1350228826260156) := rfl
  have hInt35 : (1350228826260156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1350228826260156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-144756381565039 : Int) * 1350228826260156 = (-144756381565039 : Int) * 1350228826260156 := rfl
  have hBridge38 : ((q11EdgeS003G008082P04AtanReduced - ((q11EdgeS003G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P04AtanReduced * ((q11EdgeS003G008082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082P04AtanDown_exact : rdn q11EdgeS003G008082P04AtanRatio = q11EdgeS003G008082P04AtanDown := by
  have hBridge1 : q11EdgeS003G008082P04AtanRatio = N3.frac (-144756381565039) (1350228826260156) := rfl
  have hInt2 : 0 < (1350228826260156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-117877297263 : Int) * 1350228826260156 ≤ (-144756381565039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 600200081829764 rfl
  have hInt4 : (-144756381565039 : Int) * 1099511627776 < ((-117877297263 : Int)+1) * 1350228826260156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750028744430391 rfl
  have hBridge5 : (rdn q11EdgeS003G008082P04AtanRatio) = N3.frac (-117877297263) 1099511627776 := root129_rdn_cert (-117877297263 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117877297263 : Int) * 1099511627776 = (-117877297263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082P04AtanRatio) = q11EdgeS003G008082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082P04AtanUp_exact : rup q11EdgeS003G008082P04AtanRatio = q11EdgeS003G008082P04AtanUp := by
  have hBridge1 : q11EdgeS003G008082P04AtanRatio = N3.frac (-144756381565039) (1350228826260156) := rfl
  have hInt2 : 0 < (1350228826260156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-117877297262 : Int)-1) * 1350228826260156 < (-144756381565039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600200081829763 rfl
  have hInt4 : (-144756381565039 : Int) * 1099511627776 ≤ (-117877297262 : Int) * 1350228826260156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750028744430392 rfl
  have hBridge5 : (rup q11EdgeS003G008082P04AtanRatio) = N3.frac (-117877297262) 1099511627776 := root129_rup_cert (-117877297262 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P04AtanUp = N3.frac (-58938648631) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117877297262 : Int) * 549755813888 = (-58938648631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082P04AtanRatio) = q11EdgeS003G008082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082P04AtanH0 : Rat := ((90034851486792896312437516913467759562156204406046953909151182622110508934944970827491066304812984391346319194252851716887 : Rat) / (35 * 2 ^ 400))
def q11EdgeS003G008082P04AtanH1 : Rat := ((74248182152285664041557516697621622673863471550107519120394782663400960559982420110009456825301851 : Rat) / (105 * 2 ^ 320))
def q11EdgeS003G008082P04AtanH2 : Rat := ((12267290380473768255455937871778353903495986746308334637272945479728697687 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G008082P04AtanH3 : Rat := ((1448559317946229276041091438830945146137743434421 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G008082P04AtanH4 : Rat := ((1197557136442786719649765 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G008082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P04AtanP1 : Rat := ((13895057210029667291169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G008082P04AtanP2 : Rat := ((193072614869997441516118845705145306225386561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G008082P04AtanP3 : Rat := ((2682755029308639103902208911411900567967058150381397021444766579809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G008082P04AtanP4 : Rat := ((37277034612738357170553925594502786342610889775987850121246347975378277100064433879406721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G008082P04AtanP5 : Rat := ((517966528564255576286033523524293020038613049794563295558277838355602179055191644430263805662069917424882546849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G008082P04AtanP6 : Rat := ((7197174547280797057374667059055341986410694948018395623719587857948752235011247212880854678903191983076777525056840008492995566476481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G008082P04AtanH6_exact : hsum (-q11EdgeS003G008082P04AtanDown ^ 2) 6 0 = q11EdgeS003G008082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge8 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (-13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082P04AtanH5_exact : hsum (-q11EdgeS003G008082P04AtanDown ^ 2) 5 1 = q11EdgeS003G008082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge8 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (-13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13895057210029667291169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH6)) = q11EdgeS003G008082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P04AtanDown ^ 2) 5 0 q11EdgeS003G008082P04AtanH6 q11EdgeS003G008082P04AtanH5 q11EdgeS003G008082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6477c4394bf5c9da : q11EdgeS003G008082P04AtanH4 = N3.frac (1197557136442786719649765) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanH4_exact : hsum (-q11EdgeS003G008082P04AtanDown ^ 2) 4 2 = q11EdgeS003G008082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge8 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (-13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P04AtanH4 = N3.frac (1197557136442786719649765) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6477c4394bf5c9da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-13895057210029667291169 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1263187019093606117379 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH5) = N3.frac (-1263187019093606117379) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1263187019093606117379 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1197557136442786719649765 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH5)) = N3.frac (1197557136442786719649765) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1197557136442786719649765 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1197557136442786719649765 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH5)) = q11EdgeS003G008082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P04AtanDown ^ 2) 4 1 q11EdgeS003G008082P04AtanH5 q11EdgeS003G008082P04AtanH4 q11EdgeS003G008082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7598c1d4b7ee2ee6 : q11EdgeS003G008082P04AtanH3 = N3.frac (1448559317946229276041091438830945146137743434421) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanH3_exact : hsum (-q11EdgeS003G008082P04AtanDown ^ 2) 3 3 = q11EdgeS003G008082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge8 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (-13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P04AtanH3 = N3.frac (1448559317946229276041091438830945146137743434421) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7598c1d4b7ee2ee6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P04AtanH4 = N3.frac (1197557136442786719649765) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6477c4394bf5c9da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-13895057210029667291169 : Int) * (1197557136442786719649765 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1848902769239091737513341983619696216884158365 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH4) = N3.frac (-1848902769239091737513341983619696216884158365) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1848902769239091737513341983619696216884158365 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1448559317946229276041091438830945146137743434421 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH4)) = N3.frac (1448559317946229276041091438830945146137743434421) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1448559317946229276041091438830945146137743434421 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1448559317946229276041091438830945146137743434421 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH4)) = q11EdgeS003G008082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P04AtanDown ^ 2) 3 2 q11EdgeS003G008082P04AtanH4 q11EdgeS003G008082P04AtanH3 q11EdgeS003G008082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d2c3003b3449241c : q11EdgeS003G008082P04AtanH2 = N3.frac (12267290380473768255455937871778353903495986746308334637272945479728697687) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanH2_exact : hsum (-q11EdgeS003G008082P04AtanDown ^ 2) 2 4 = q11EdgeS003G008082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge8 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (-13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P04AtanH2 = N3.frac (12267290380473768255455937871778353903495986746308334637272945479728697687) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2c3003b3449241c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P04AtanH3 = N3.frac (1448559317946229276041091438830945146137743434421) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7598c1d4b7ee2ee6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-13895057210029667291169 : Int) * (1448559317946229276041091438830945146137743434421 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-20127814594984410325428926684415141459280106364199613915659585863928149 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH3) = N3.frac (-20127814594984410325428926684415141459280106364199613915659585863928149) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-20127814594984410325428926684415141459280106364199613915659585863928149 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12267290380473768255455937871778353903495986746308334637272945479728697687 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH3)) = N3.frac (12267290380473768255455937871778353903495986746308334637272945479728697687) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12267290380473768255455937871778353903495986746308334637272945479728697687 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12267290380473768255455937871778353903495986746308334637272945479728697687 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH3)) = q11EdgeS003G008082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P04AtanDown ^ 2) 2 3 q11EdgeS003G008082P04AtanH3 q11EdgeS003G008082P04AtanH2 q11EdgeS003G008082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1fcbb0d52a63b2b3 : q11EdgeS003G008082P04AtanH1 = N3.frac (74248182152285664041557516697621622673863471550107519120394782663400960559982420110009456825301851) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanH1_exact : hsum (-q11EdgeS003G008082P04AtanDown ^ 2) 1 5 = q11EdgeS003G008082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge8 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (-13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P04AtanH1 = N3.frac (74248182152285664041557516697621622673863471550107519120394782663400960559982420110009456825301851) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1fcbb0d52a63b2b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P04AtanH2 = N3.frac (12267290380473768255455937871778353903495986746308334637272945479728697687) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2c3003b3449241c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-13895057210029667291169 : Int) * (12267290380473768255455937871778353903495986746308334637272945479728697687 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-170454701648729614089414339437567112410395577458442609250557870125576614113333046931405405826103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH2) = N3.frac (-170454701648729614089414339437567112410395577458442609250557870125576614113333046931405405826103) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-170454701648729614089414339437567112410395577458442609250557870125576614113333046931405405826103 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74248182152285664041557516697621622673863471550107519120394782663400960559982420110009456825301851 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH2)) = N3.frac (74248182152285664041557516697621622673863471550107519120394782663400960559982420110009456825301851) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74248182152285664041557516697621622673863471550107519120394782663400960559982420110009456825301851 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74248182152285664041557516697621622673863471550107519120394782663400960559982420110009456825301851 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH2)) = q11EdgeS003G008082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P04AtanDown ^ 2) 1 4 q11EdgeS003G008082P04AtanH2 q11EdgeS003G008082P04AtanH1 q11EdgeS003G008082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d5094204d5bfe554 : q11EdgeS003G008082P04AtanH0 = N3.frac (90034851486792896312437516913467759562156204406046953909151182622110508934944970827491066304812984391346319194252851716887) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanH0_exact : hsum (-q11EdgeS003G008082P04AtanDown ^ 2) 0 6 = q11EdgeS003G008082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge8 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (-13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P04AtanH0 = N3.frac (90034851486792896312437516913467759562156204406046953909151182622110508934944970827491066304812984391346319194252851716887) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5094204d5bfe554
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P04AtanH1 = N3.frac (74248182152285664041557516697621622673863471550107519120394782663400960559982420110009456825301851) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1fcbb0d52a63b2b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-13895057210029667291169 : Int) * (74248182152285664041557516697621622673863471550107519120394782663400960559982420110009456825301851 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-343894246248904325519654106637656039383498342975869039921894856812157835644470984546521059991839708910291824793310551273 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH1) = N3.frac (-343894246248904325519654106637656039383498342975869039921894856812157835644470984546521059991839708910291824793310551273) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-343894246248904325519654106637656039383498342975869039921894856812157835644470984546521059991839708910291824793310551273 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90034851486792896312437516913467759562156204406046953909151182622110508934944970827491066304812984391346319194252851716887 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH1)) = N3.frac (90034851486792896312437516913467759562156204406046953909151182622110508934944970827491066304812984391346319194252851716887) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90034851486792896312437516913467759562156204406046953909151182622110508934944970827491066304812984391346319194252851716887 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90034851486792896312437516913467759562156204406046953909151182622110508934944970827491066304812984391346319194252851716887 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P04AtanDown ^ 2)) * q11EdgeS003G008082P04AtanH1)) = q11EdgeS003G008082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P04AtanDown ^ 2) 0 5 q11EdgeS003G008082P04AtanH1 q11EdgeS003G008082P04AtanH0 q11EdgeS003G008082P04AtanH1_exact hBridge33
theorem q11EdgeS003G008082P04AtanP0_exact : (q11EdgeS003G008082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_49af439eb048963c : q11EdgeS003G008082P04AtanP1 = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanP1_exact : (q11EdgeS003G008082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G008082P04AtanP1 = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49af439eb048963c
  have hBridge2 : q11EdgeS003G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge10 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13895057210029667291169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P04AtanP0 * (q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13895057210029667291169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13895057210029667291169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P04AtanP0 * (q11EdgeS003G008082P04AtanDown ^ 2)) = q11EdgeS003G008082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04AtanDown ^ 2) 0 q11EdgeS003G008082P04AtanP0 q11EdgeS003G008082P04AtanP1 q11EdgeS003G008082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_827c7469f609deac : q11EdgeS003G008082P04AtanP2 = N3.frac (193072614869997441516118845705145306225386561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanP2_exact : (q11EdgeS003G008082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G008082P04AtanP2 = N3.frac (193072614869997441516118845705145306225386561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_827c7469f609deac
  have hBridge2 : q11EdgeS003G008082P04AtanP1 = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49af439eb048963c
  have hBridge3 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge10 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13895057210029667291169 : Int) * (13895057210029667291169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (193072614869997441516118845705145306225386561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P04AtanP1 * (q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (193072614869997441516118845705145306225386561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193072614869997441516118845705145306225386561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (193072614869997441516118845705145306225386561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P04AtanP1 * (q11EdgeS003G008082P04AtanDown ^ 2)) = q11EdgeS003G008082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04AtanDown ^ 2) 1 q11EdgeS003G008082P04AtanP1 q11EdgeS003G008082P04AtanP2 q11EdgeS003G008082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6fc89796a33ef789 : q11EdgeS003G008082P04AtanP3 = N3.frac (2682755029308639103902208911411900567967058150381397021444766579809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanP3_exact : (q11EdgeS003G008082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G008082P04AtanP3 = N3.frac (2682755029308639103902208911411900567967058150381397021444766579809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fc89796a33ef789
  have hBridge2 : q11EdgeS003G008082P04AtanP2 = N3.frac (193072614869997441516118845705145306225386561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_827c7469f609deac
  have hBridge3 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge10 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193072614869997441516118845705145306225386561 : Int) * (13895057210029667291169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2682755029308639103902208911411900567967058150381397021444766579809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P04AtanP2 * (q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (2682755029308639103902208911411900567967058150381397021444766579809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2682755029308639103902208911411900567967058150381397021444766579809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2682755029308639103902208911411900567967058150381397021444766579809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P04AtanP2 * (q11EdgeS003G008082P04AtanDown ^ 2)) = q11EdgeS003G008082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04AtanDown ^ 2) 2 q11EdgeS003G008082P04AtanP2 q11EdgeS003G008082P04AtanP3 q11EdgeS003G008082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0a7d8522348f9f44 : q11EdgeS003G008082P04AtanP4 = N3.frac (37277034612738357170553925594502786342610889775987850121246347975378277100064433879406721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanP4_exact : (q11EdgeS003G008082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G008082P04AtanP4 = N3.frac (37277034612738357170553925594502786342610889775987850121246347975378277100064433879406721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a7d8522348f9f44
  have hBridge2 : q11EdgeS003G008082P04AtanP3 = N3.frac (2682755029308639103902208911411900567967058150381397021444766579809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fc89796a33ef789
  have hBridge3 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge10 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2682755029308639103902208911411900567967058150381397021444766579809 : Int) * (13895057210029667291169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37277034612738357170553925594502786342610889775987850121246347975378277100064433879406721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P04AtanP3 * (q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (37277034612738357170553925594502786342610889775987850121246347975378277100064433879406721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37277034612738357170553925594502786342610889775987850121246347975378277100064433879406721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37277034612738357170553925594502786342610889775987850121246347975378277100064433879406721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P04AtanP3 * (q11EdgeS003G008082P04AtanDown ^ 2)) = q11EdgeS003G008082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04AtanDown ^ 2) 3 q11EdgeS003G008082P04AtanP3 q11EdgeS003G008082P04AtanP4 q11EdgeS003G008082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc70f1fba60b3372 : q11EdgeS003G008082P04AtanP5 = N3.frac (517966528564255576286033523524293020038613049794563295558277838355602179055191644430263805662069917424882546849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanP5_exact : (q11EdgeS003G008082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G008082P04AtanP5 = N3.frac (517966528564255576286033523524293020038613049794563295558277838355602179055191644430263805662069917424882546849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc70f1fba60b3372
  have hBridge2 : q11EdgeS003G008082P04AtanP4 = N3.frac (37277034612738357170553925594502786342610889775987850121246347975378277100064433879406721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a7d8522348f9f44
  have hBridge3 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge10 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37277034612738357170553925594502786342610889775987850121246347975378277100064433879406721 : Int) * (13895057210029667291169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (517966528564255576286033523524293020038613049794563295558277838355602179055191644430263805662069917424882546849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P04AtanP4 * (q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (517966528564255576286033523524293020038613049794563295558277838355602179055191644430263805662069917424882546849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (517966528564255576286033523524293020038613049794563295558277838355602179055191644430263805662069917424882546849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (517966528564255576286033523524293020038613049794563295558277838355602179055191644430263805662069917424882546849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P04AtanP4 * (q11EdgeS003G008082P04AtanDown ^ 2)) = q11EdgeS003G008082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04AtanDown ^ 2) 4 q11EdgeS003G008082P04AtanP4 q11EdgeS003G008082P04AtanP5 q11EdgeS003G008082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9201736c808caa6b : q11EdgeS003G008082P04AtanP6 = N3.frac (7197174547280797057374667059055341986410694948018395623719587857948752235011247212880854678903191983076777525056840008492995566476481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanP6_exact : (q11EdgeS003G008082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G008082P04AtanP6 = N3.frac (7197174547280797057374667059055341986410694948018395623719587857948752235011247212880854678903191983076777525056840008492995566476481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9201736c808caa6b
  have hBridge2 : q11EdgeS003G008082P04AtanP5 = N3.frac (517966528564255576286033523524293020038613049794563295558277838355602179055191644430263805662069917424882546849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc70f1fba60b3372
  have hBridge3 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117877297263 : Int) * (-117877297263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13895057210029667291169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P04AtanDown ^ 2) = (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanDown) := pow_two q11EdgeS003G008082P04AtanDown
  have hBridge10 : (q11EdgeS003G008082P04AtanDown ^ 2) = N3.frac (13895057210029667291169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (517966528564255576286033523524293020038613049794563295558277838355602179055191644430263805662069917424882546849 : Int) * (13895057210029667291169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7197174547280797057374667059055341986410694948018395623719587857948752235011247212880854678903191983076777525056840008492995566476481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P04AtanP5 * (q11EdgeS003G008082P04AtanDown ^ 2)) = N3.frac (7197174547280797057374667059055341986410694948018395623719587857948752235011247212880854678903191983076777525056840008492995566476481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7197174547280797057374667059055341986410694948018395623719587857948752235011247212880854678903191983076777525056840008492995566476481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7197174547280797057374667059055341986410694948018395623719587857948752235011247212880854678903191983076777525056840008492995566476481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P04AtanP5 * (q11EdgeS003G008082P04AtanDown ^ 2)) = q11EdgeS003G008082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P04AtanDown ^ 2) 5 q11EdgeS003G008082P04AtanP5 q11EdgeS003G008082P04AtanP6 q11EdgeS003G008082P04AtanP5_exact hBridge19
def q11EdgeS003G008082P04AtanSeries : QI := ⟨((-166795307205998452176166313168540862508549236439156542986703758110569214039468795194629665072587773835398495478064633208198750105532309719740382582082334903533 : Rat) / (455 * 2 ^ 520)), ((-166795307204518669741923090585847774718323331333409912744155897864167230372221142119542826765762754986033546312853702970661383112869201670993304166284510868243 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G008082P04AtanShifted : QI := ⟨((20580103845211461552975510450045234525210168188045955715044217456193629522770988179457216298550032498112377124978922958882252056848964585280980406355951128111861201685260451 : Rat) / (43392181396484375 * 2 ^ 520)), ((20580103845352584603414077184173472746430439295655577159403563207762155564614605995334774096484655487107043587086761786020393385121424744502054407700412102635855760293549917 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G008082P04AtanPositive : QI := ⟨((213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923 : Rat) / (43392181396484375 * 2 ^ 520)), ((213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G008082P04AtanValue : QI := ⟨((196897588449 : Rat) / 137438953472), ((787590353797 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_af32e64a355ac77c : q11EdgeS003G008082P04AtanSeries.lo = N3.frac (-166795307205998452176166313168540862508549236439156542986703758110569214039468795194629665072587773835398495478064633208198750105532309719740382582082334903533) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_258f2ee5840dd555 : q11EdgeS003G008082P04AtanSeries.hi = N3.frac (-166795307204518669741923090585847774718323331333409912744155897864167230372221142119542826765762754986033546312853702970661383112869201670993304166284510868243) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanSeries_exact : atser q11EdgeS003G008082P04AtanRatio = q11EdgeS003G008082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082P04AtanRatio q11EdgeS003G008082P04AtanDown q11EdgeS003G008082P04AtanUp q11EdgeS003G008082P04AtanH0 q11EdgeS003G008082P04AtanP6 q11EdgeS003G008082P04AtanSeries
    q11EdgeS003G008082P04AtanDown_exact q11EdgeS003G008082P04AtanUp_exact q11EdgeS003G008082P04AtanH0_exact q11EdgeS003G008082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P04AtanDown = N3.frac (-117877297263) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P04AtanUp = N3.frac (-58938648631) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G008082P04AtanH0 = N3.frac (90034851486792896312437516913467759562156204406046953909151182622110508934944970827491066304812984391346319194252851716887) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5094204d5bfe554
  have hBridge7 : q11EdgeS003G008082P04AtanP6 = N3.frac (7197174547280797057374667059055341986410694948018395623719587857948752235011247212880854678903191983076777525056840008492995566476481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9201736c808caa6b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-117877297263 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117877297262 rfl
  have hBridge11 : q11EdgeS003G008082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-117877297263 : Int) * (90034851486792896312437516913467759562156204406046953909151182622110508934944970827491066304812984391346319194252851716887 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (-10613064952738743757137933705322429342074897632011387140684673849954520258160725854779027515289283128720909192441826043016948815980281 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanH0) = N3.frac (-10613064952738743757137933705322429342074897632011387140684673849954520258160725854779027515289283128720909192441826043016948815980281) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G008082P04AtanDown) = N3.frac (117877297263) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-117877297263) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (117877297263 : Int) * (7197174547280797057374667059055341986410694948018395623719587857948752235011247212880854678903191983076777525056840008492995566476481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (848383483563515963063729295285920523300258394789976753729532151687270484626356423861136749586575976188699769673242560652560283042889228335171503 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G008082P04AtanDown) * q11EdgeS003G008082P04AtanP6) = N3.frac (848383483563515963063729295285920523300258394789976753729532151687270484626356423861136749586575976188699769673242560652560283042889228335171503) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (848383483563515963063729295285920523300258394789976753729532151687270484626356423861136749586575976188699769673242560652560283042889228335171503 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (848383483563515963063729295285920523300258394789976753729532151687270484626356423861136749586575976188699769673242560652560283042889228335171503 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G008082P04AtanDown) * q11EdgeS003G008082P04AtanP6) / (13 : Rat)) = N3.frac (848383483563515963063729295285920523300258394789976753729532151687270484626356423861136749586575976188699769673242560652560283042889228335171503) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-10613064952738743757137933705322429342074897632011387140684673849954520258160725854779027515289283128720909192441826043016948815980281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (848383483563515963063729295285920523300258394789976753729532151687270484626356423861136749586575976188699769673242560652560283042889228335171503 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-166795307205998452176166313168540862508549236439156542986703758110569214039468795194629665072587773835398495478064633208198750105532309719740382582082334903533 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanH0) - (((-q11EdgeS003G008082P04AtanDown) * q11EdgeS003G008082P04AtanP6) / (13 : Rat))) = N3.frac (-166795307205998452176166313168540862508549236439156542986703758110569214039468795194629665072587773835398495478064633208198750105532309719740382582082334903533) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-10613064952738743757137933705322429342074897632011387140684673849954520258160725854779027515289283128720909192441826043016948815980281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (848383483563515963063729295285920523300258394789976753729532151687270484626356423861136749586575976188699769673242560652560283042889228335171503 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-166795307205939065332316867051126401457879222002525524899068459737808146788850686260705820122917494262927435159731424224321623126286630499927380336098872898323 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanH0) + (((-q11EdgeS003G008082P04AtanDown) * q11EdgeS003G008082P04AtanP6) / (13 : Rat))) = N3.frac (-166795307205939065332316867051126401457879222002525524899068459737808146788850686260705820122917494262927435159731424224321623126286630499927380336098872898323) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-58938648631 : Int) * 1099511627776 - (-117877297263 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G008082P04AtanUp - q11EdgeS003G008082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-166795307205939065332316867051126401457879222002525524899068459737808146788850686260705820122917494262927435159731424224321623126286630499927380336098872898323 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-166795307204518669741923090585847774718323331333409912744155897864167230372221142119542826765762754986033546312853702970661383112869201670993304166284510868243 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanH0) + (((-q11EdgeS003G008082P04AtanDown) * q11EdgeS003G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P04AtanUp - q11EdgeS003G008082P04AtanDown)) = N3.frac (-166795307204518669741923090585847774718323331333409912744155897864167230372221142119542826765762754986033546312853702970661383112869201670993304166284510868243) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G008082P04AtanSeries.lo = N3.frac (-166795307205998452176166313168540862508549236439156542986703758110569214039468795194629665072587773835398495478064633208198750105532309719740382582082334903533) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af32e64a355ac77c
  have hBridge53 : q11EdgeS003G008082P04AtanSeries.hi = N3.frac (-166795307204518669741923090585847774718323331333409912744155897864167230372221142119542826765762754986033546312853702970661383112869201670993304166284510868243) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_258f2ee5840dd555
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-166795307205998452176166313168540862508549236439156542986703758110569214039468795194629665072587773835398495478064633208198750105532309719740382582082334903533 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-166795307205998452176166313168540862508549236439156542986703758110569214039468795194629665072587773835398495478064633208198750105532309719740382582082334903533 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanH0) - (((-q11EdgeS003G008082P04AtanDown) * q11EdgeS003G008082P04AtanP6) / (13 : Rat))) = q11EdgeS003G008082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-166795307204518669741923090585847774718323331333409912744155897864167230372221142119542826765762754986033546312853702970661383112869201670993304166284510868243 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-166795307204518669741923090585847774718323331333409912744155897864167230372221142119542826765762754986033546312853702970661383112869201670993304166284510868243 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G008082P04AtanDown * q11EdgeS003G008082P04AtanH0) + (((-q11EdgeS003G008082P04AtanDown) * q11EdgeS003G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P04AtanUp - q11EdgeS003G008082P04AtanDown)) = q11EdgeS003G008082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_817766d75b00860e : q11EdgeS003G008082P04AtanShifted.lo = N3.frac (20580103845211461552975510450045234525210168188045955715044217456193629522770988179457216298550032498112377124978922958882252056848964585280980406355951128111861201685260451) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a01f12132812a89c : q11EdgeS003G008082P04AtanShifted.hi = N3.frac (20580103845352584603414077184173472746430439295655577159403563207762155564614605995334774096484655487107043587086761786020393385121424744502054407700412102635855760293549917) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanShifted_exact : atanS q11EdgeS003G008082P04AtanReduced = q11EdgeS003G008082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082P04AtanReduced q11EdgeS003G008082P04AtanRatio q11EdgeS003G008082P04AtanIndex q11EdgeS003G008082P04AtanSeries q11EdgeS003G008082P04AtanShifted
    q11EdgeS003G008082P04AtanIndex_exact q11EdgeS003G008082P04AtanRatio_exact q11EdgeS003G008082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G008082P04AtanSeries.lo = N3.frac (-166795307205998452176166313168540862508549236439156542986703758110569214039468795194629665072587773835398495478064633208198750105532309719740382582082334903533) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af32e64a355ac77c
  have hBridge9 : q11EdgeS003G008082P04AtanSeries.hi = N3.frac (-166795307204518669741923090585847774718323331333409912744155897864167230372221142119542826765762754986033546312853702970661383112869201670993304166284510868243) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_258f2ee5840dd555
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-166795307205998452176166313168540862508549236439156542986703758110569214039468795194629665072587773835398495478064633208198750105532309719740382582082334903533 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (20580103845211461552975510450045234525210168188045955715044217456193629522770988179457216298550032498112377124978922958882252056848964585280980406355951128111861201685260451 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G008082P04AtanSeries.lo) = N3.frac (20580103845211461552975510450045234525210168188045955715044217456193629522770988179457216298550032498112377124978922958882252056848964585280980406355951128111861201685260451) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-166795307204518669741923090585847774718323331333409912744155897864167230372221142119542826765762754986033546312853702970661383112869201670993304166284510868243 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (20580103845352584603414077184173472746430439295655577159403563207762155564614605995334774096484655487107043587086761786020393385121424744502054407700412102635855760293549917 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G008082P04AtanSeries.hi) = N3.frac (20580103845352584603414077184173472746430439295655577159403563207762155564614605995334774096484655487107043587086761786020393385121424744502054407700412102635855760293549917) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G008082P04AtanShifted.lo = N3.frac (20580103845211461552975510450045234525210168188045955715044217456193629522770988179457216298550032498112377124978922958882252056848964585280980406355951128111861201685260451) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_817766d75b00860e
  have hBridge21 : q11EdgeS003G008082P04AtanShifted.hi = N3.frac (20580103845352584603414077184173472746430439295655577159403563207762155564614605995334774096484655487107043587086761786020393385121424744502054407700412102635855760293549917) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a01f12132812a89c
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (20580103845211461552975510450045234525210168188045955715044217456193629522770988179457216298550032498112377124978922958882252056848964585280980406355951128111861201685260451 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (20580103845211461552975510450045234525210168188045955715044217456193629522770988179457216298550032498112377124978922958882252056848964585280980406355951128111861201685260451 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G008082P04AtanSeries.lo) = q11EdgeS003G008082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (20580103845352584603414077184173472746430439295655577159403563207762155564614605995334774096484655487107043587086761786020393385121424744502054407700412102635855760293549917 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (20580103845352584603414077184173472746430439295655577159403563207762155564614605995334774096484655487107043587086761786020393385121424744502054407700412102635855760293549917 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G008082P04AtanSeries.hi) = q11EdgeS003G008082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G008082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c204a33b3b3eba7d : q11EdgeS003G008082P04AtanPositive.lo = N3.frac (213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7eec6e73149bbc0e : q11EdgeS003G008082P04AtanPositive.hi = N3.frac (213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P04AtanPositive_exact : atanP q11EdgeS003G008082P04AtanMagnitude = q11EdgeS003G008082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082P04AtanMagnitude q11EdgeS003G008082P04AtanReduced q11EdgeS003G008082P04AtanShifted q11EdgeS003G008082P04AtanPositive
    q11EdgeS003G008082P04AtanReduced_exact q11EdgeS003G008082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P04AtanMagnitude = N3.frac (326215981565039) (45364900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45364900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45364899999999 rfl
  have hInt7 : (1 : Int) * 45364900000000 < (326215981565039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280851081565038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082P04AtanShifted.lo = N3.frac (20580103845211461552975510450045234525210168188045955715044217456193629522770988179457216298550032498112377124978922958882252056848964585280980406355951128111861201685260451) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_817766d75b00860e
  have hBridge24 : q11EdgeS003G008082P04AtanShifted.hi = N3.frac (20580103845352584603414077184173472746430439295655577159403563207762155564614605995334774096484655487107043587086761786020393385121424744502054407700412102635855760293549917) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a01f12132812a89c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (20580103845352584603414077184173472746430439295655577159403563207762155564614605995334774096484655487107043587086761786020393385121424744502054407700412102635855760293549917 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P04AtanShifted.hi) = N3.frac (213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (20580103845211461552975510450045234525210168188045955715044217456193629522770988179457216298550032498112377124978922958882252056848964585280980406355951128111861201685260451 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P04AtanShifted.lo) = N3.frac (213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082P04AtanPositive.lo = N3.frac (213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c204a33b3b3eba7d
  have hBridge46 : q11EdgeS003G008082P04AtanPositive.hi = N3.frac (213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eec6e73149bbc0e
  have hInt47 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P04AtanShifted.hi) = q11EdgeS003G008082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P04AtanShifted.lo) = q11EdgeS003G008082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082P04AtanValue_exact : atanI q11EdgeS003G008082P04AtanArgument = q11EdgeS003G008082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082P04AtanArgument q11EdgeS003G008082P04AtanMagnitude q11EdgeS003G008082P04AtanPositive q11EdgeS003G008082P04AtanValue
    q11EdgeS003G008082P04AtanMagnitude_exact q11EdgeS003G008082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P04AtanArgument = N3.frac (326215981565039) (45364900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45364900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45364899999999 rfl
  have hInt7 : (0 : Int) * 45364900000000 ≤ (326215981565039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326215981565039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P04AtanPositive.lo = N3.frac (213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c204a33b3b3eba7d
  have hBridge10 : q11EdgeS003G008082P04AtanPositive.hi = N3.frac (213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eec6e73149bbc0e
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1575180707592 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9995592323265891877230480313920931542222901427656328506882138110550161506040710619248564080210406461993878624039863333078171607470587415963010000222448130029870678433333248 rfl
  have hInt13 : (213373158563339303578131060471032572273058781047091155748553834031355189427150057162327912243918247053162419301780441187820305760936475209105054400164385312954901004677621923 : Int) * 1099511627776 < ((1575180707592 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138943680336008563208369650891734829883634311667303119414607619137823926230371981627940225120618232688371465503764119897841213565367197967963438005094159869970129321566666751 rfl
  have hBridge14 : (rdn q11EdgeS003G008082P04AtanPositive.lo) = N3.frac (1575180707592) 1099511627776 := root129_rdn_cert (1575180707592 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1575180707594 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16222755387216807928235509720782249091091721293682216901841381563036100757349890368889980735843427716921563373633941301451029044327917915338423118489913798114314428721659903 rfl
  have hInt17 : (213373158563480426629314323568457182769707052810729056000042465848398512708601123764447340480534933503393029709892423210710273809847955284480725327373035214398527803312494429 : Int) * 1099511627776 ≤ (1575180707594 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132716517272057647157364621484873512334765491801277231019648375685337986979062801878298808464985211433443780754170041929468356128509867468588024886826694201885685571278340096 rfl
  have hBridge18 : (rup q11EdgeS003G008082P04AtanPositive.hi) = N3.frac (1575180707594) 1099511627776 := root129_rup_cert (1575180707594 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082P04AtanValue.lo = N3.frac (196897588449) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G008082P04AtanValue.hi = N3.frac (787590353797) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1575180707592 : Int) * 137438953472 = (196897588449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082P04AtanPositive.lo) = q11EdgeS003G008082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1575180707594 : Int) * 549755813888 = (787590353797 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082P04AtanPositive.hi) = q11EdgeS003G008082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082P04 : EV := ⟨⟨((-135383349331 : Rat) / 274877906944), ((-541533395535 : Rat) / 1099511627776)⟩, ⟨((274224457855 : Rat) / 549755813888), ((1096897833611 : Rat) / 2199023255552)⟩, ⟨((196897588449 : Rat) / 137438953472), ((787590353797 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G008082P04AtU_exact : edge q11EdgeS003G008082P04U q11EdgeS003G008082Y = q11EdgeS003G008082P04 := by
  refine q11Edge082_exact q11EdgeS003G008082P04U q11EdgeS003G008082Y q11EdgeS003G008082P04LogArgument q11EdgeS003G008082P04AtanArgument q11EdgeS003G008082P04LogValue q11EdgeS003G008082P04AtanValue q11EdgeS003G008082P04
    q11EdgeS003G008082P04LogArgument_exact q11EdgeS003G008082P04AtanArgument_exact q11EdgeS003G008082P04LogValue_exact q11EdgeS003G008082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P04U = N3.frac (32947814138068939) (20200162032805000) := rfl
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
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (32947814138068939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32947814138068939 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082P04LogValue.lo = N3.frac (274224457855) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G008082P04LogValue.hi = N3.frac (1096897833611) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (274224457855 : Int) * (549755813888 : Int) = (274224457855 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.lo) = N3.frac (274224457855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1096897833611 : Int) * (2199023255552 : Int) = (1096897833611 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.hi) = N3.frac (1096897833611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082P04AtanValue.lo = N3.frac (196897588449) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G008082P04AtanValue.hi = N3.frac (787590353797) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((274224457855 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-275531356033 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.lo) - (1 : Rat)) = N3.frac (-275531356033) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11105156519014189330595840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32947814138068939 : Int) * (-275531356033 : Int) * (11105156519014189330595840000 : Int) = (-9078155907785383850707558987 : Int) * 20200162032805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9078155907785383850707558987) (11105156519014189330595840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (17351807060959670829056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (196897588449 : Int) * (17351807060959670829056 : Int) = (5638476127707712813125 : Int) * 4040032406561 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082P04AtanValue.lo) = N3.frac (5638476127707712813125) (17351807060959670829056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11105156519014189330595840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (17351807060959670829056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11105156519014189330595840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9078155907785383850707558987 : Int) * 17351807060959670829056 + (5638476127707712813125 : Int) * 11105156519014189330595840000) * (11105156519014189330595840000 : Int) = (-5469531186052447650307558987 : Int) * 11105156519014189330595840000 * 17351807060959670829056 := rfl
  have hBridge57 : ((q11EdgeS003G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P04AtanValue.lo)) = N3.frac (-5469531186052447650307558987) (11105156519014189330595840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1096897833611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1102125421941 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1102125421941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32947814138068939 : Int) * (-1102125421941 : Int) * (44420626076056757322383360000 : Int) = (-36312623558952874626321190599 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.hi) - (1 : Rat))) = N3.frac (-36312623558952874626321190599) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (787590353797 : Int) * (69407228243838683316224 : Int) = (22553904510859487845625 : Int) * 4040032406561 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082P04AtanValue.hi) = N3.frac (22553904510859487845625) (69407228243838683316224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-36312623558952874626321190599 : Int) * 69407228243838683316224 + (22553904510859487845625 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (-21878124672002802405121190599 : Int) * 44420626076056757322383360000 * 69407228243838683316224 := rfl
  have hBridge77 : ((q11EdgeS003G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P04AtanValue.hi)) = N3.frac (-21878124672002802405121190599) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11105156519014189330595840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-541533397324 : Int) * 11105156519014189330595840000 ≤ (-5469531186052447650307558987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8397127860628003548024537088 rfl
  have hInt80 : (-5469531186052447650307558987 : Int) * 1099511627776 < ((-541533397324 : Int)+1) * 11105156519014189330595840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2708028658386185782571302911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P04AtanValue.lo))) = N3.frac (-541533397324) 1099511627776 := root129_rdn_cert (-541533397324 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-541533395535 : Int)-1) * 44420626076056757322383360000 < (-21878124672002802405121190599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1932215759304283047042482175 rfl
  have hInt84 : (-21878124672002802405121190599 : Int) * 1099511627776 ≤ (-541533395535 : Int) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42488410316752474275340877824 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P04AtanValue.hi))) = N3.frac (-541533395535) 1099511627776 := root129_rup_cert (-541533395535 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082P04.g.lo = N3.frac (-135383349331) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-541533397324 : Int) * 274877906944 = (-135383349331 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P04AtanValue.lo))) = q11EdgeS003G008082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082P04.g.hi = N3.frac (-541533395535) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-541533395535 : Int) * 1099511627776 = (-541533395535 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P04AtanValue.hi))) = q11EdgeS003G008082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082P04.l.lo = N3.frac (274224457855) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (274224457855 : Int) * 549755813888 = (274224457855 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.lo) = q11EdgeS003G008082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082P04.l.hi = N3.frac (1096897833611) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1096897833611 : Int) * 2199023255552 = (1096897833611 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P04LogValue.hi) = q11EdgeS003G008082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082P04.a.lo = N3.frac (196897588449) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (196897588449 : Int) * 137438953472 = (196897588449 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G008082P04AtanValue.lo = q11EdgeS003G008082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082P04.a.hi = N3.frac (787590353797) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (787590353797 : Int) * 549755813888 = (787590353797 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G008082P04AtanValue.hi = q11EdgeS003G008082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082P04_exact : edge (q11EdgeS003G008082X - pinnedEdge 4) q11EdgeS003G008082Y = q11EdgeS003G008082P04 := by
  rw [q11EdgeS003G008082P04U_exact]
  exact q11EdgeS003G008082P04AtU_exact

end Li2Lean.P0.Q11Data
end
