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
def q11EdgeS003G008082P06U : Rat := ((27897773629867689 : Rat) / 20200162032805000)
def q11EdgeS003G008082P06LogArgument : Rat := ((799279167827995022246499646200721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082P06AtanArgument : Rat := ((27897773629867689 : Rat) / 4581854900000000)
theorem q11EdgeS003G008082P06U_exact : q11EdgeS003G008082X - pinnedEdge 6 = q11EdgeS003G008082P06U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 32 - (32 : Int) * 20200162032805000) * (20200162032805000 : Int) = (27897773629867689 : Int) * 20200162032805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G008082X - pinnedEdge 6) = N3.frac (27897773629867689) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082P06U = N3.frac (27897773629867689) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27897773629867689 : Int) * 20200162032805000 = (27897773629867689 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X - pinnedEdge 6) = q11EdgeS003G008082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082P06LogArgument_exact : q11EdgeS003G008082P06U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082P06LogArgument := by
  have hBridge1 : q11EdgeS003G008082P06U = N3.frac (27897773629867689) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27897773629867689 : Int) * (27897773629867689 : Int) * (408046546151576629896168025000000 : Int) = (778285773503341012246499646200721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082P06U * q11EdgeS003G008082P06U) = N3.frac (778285773503341012246499646200721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06U ^ 2) = (q11EdgeS003G008082P06U * q11EdgeS003G008082P06U) := pow_two q11EdgeS003G008082P06U
  have hBridge8 : (q11EdgeS003G008082P06U ^ 2) = N3.frac (778285773503341012246499646200721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((778285773503341012246499646200721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (799279167827995022246499646200721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082P06U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (799279167827995022246499646200721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082P06LogArgument = N3.frac (799279167827995022246499646200721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (799279167827995022246499646200721 : Int) * 408046546151576629896168025000000 = (799279167827995022246499646200721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082P06U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082P06AtanArgument_exact : q11EdgeS003G008082P06U / q11EdgeS003G008082Y = q11EdgeS003G008082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G008082P06U = N3.frac (27897773629867689) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27897773629867689 : Int) * 4040032406561 * (4581854900000000 : Int) = (27897773629867689 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082P06U / q11EdgeS003G008082Y) = N3.frac (27897773629867689) (4581854900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082P06AtanArgument = N3.frac (27897773629867689) (4581854900000000) := rfl
  have hInt10 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27897773629867689 : Int) * 4581854900000000 = (27897773629867689 : Int) * 4581854900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082P06U / q11EdgeS003G008082Y) = q11EdgeS003G008082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082P06LogK : Int := 1
def q11EdgeS003G008082P06LogDown : Rat := ((269214611407 : Rat) / 274877906944)
def q11EdgeS003G008082P06LogUp : Rat := ((1076858445629 : Rat) / 1099511627776)
def q11EdgeS003G008082P06LogY : Rat := ((-5663295537 : Rat) / 544092518351)
theorem q11EdgeS003G008082P06LogK_exact : logRed q11EdgeS003G008082P06LogArgument = q11EdgeS003G008082P06LogK := by
  have hBridge1 : q11EdgeS003G008082P06LogArgument = N3.frac (799279167827995022246499646200721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-68942005177543733360141431570319 : Int) * 799279167827995022246499646200721 + (135043193102365060372275843969492 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082P06LogArgument.num = (799279167827995022246499646200721 : Int) ∧ q11EdgeS003G008082P06LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (-68942005177543733360141431570319) (135043193102365060372275843969492) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 799279167827995022246499646200721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (799279167827995022246499646200721 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 799279167827995022246499646200721 = 109 := N3.log2 hInt5 hInt6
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
  have hInt21 : (799279167827995022246499646200721 : Int) * 1 * (816093092303153259792336050000000 : Int) = (799279167827995022246499646200721 : Int) * 408046546151576629896168025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082P06LogArgument / pow2z (1 : Int)) = N3.frac (799279167827995022246499646200721) (816093092303153259792336050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (816093092303153259792336050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816093092303153259792336049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (799279167827995022246499646200721 : Int) * 3 ≤ (4 : Int) * 816093092303153259792336050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 866534865728627972429845261397837 rfl
  have hBridge42 : (q11EdgeS003G008082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (816093092303153259792336050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816093092303153259792336049999999 rfl
  have hInt45 : (2 : Int) * 816093092303153259792336050000000 ≤ (799279167827995022246499646200721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 765651318877678547154826838602163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G008082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 799279167827995022246499646200721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G008082P06LogDown_exact : rdn (q11EdgeS003G008082P06LogArgument / pow2z q11EdgeS003G008082P06LogK) = q11EdgeS003G008082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P06LogArgument = N3.frac (799279167827995022246499646200721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (816093092303153259792336050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799279167827995022246499646200721 : Int) * 1 * (816093092303153259792336050000000 : Int) = (799279167827995022246499646200721 : Int) * 408046546151576629896168025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P06LogArgument / pow2z q11EdgeS003G008082P06LogK) = N3.frac (799279167827995022246499646200721) (816093092303153259792336050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (816093092303153259792336050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1076858445628 : Int) * 816093092303153259792336050000000 ≤ (799279167827995022246499646200721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683947389637889442333551334826496 rfl
  have hInt18 : (799279167827995022246499646200721 : Int) * 1099511627776 < ((1076858445628 : Int)+1) * 816093092303153259792336050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132145702665263817458784715173503 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082P06LogArgument / pow2z q11EdgeS003G008082P06LogK)) = N3.frac (1076858445628) 1099511627776 := root129_rdn_cert (1076858445628 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P06LogDown = N3.frac (269214611407) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1076858445628 : Int) * 274877906944 = (269214611407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082P06LogArgument / pow2z q11EdgeS003G008082P06LogK)) = q11EdgeS003G008082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P06LogUp_exact : rup (q11EdgeS003G008082P06LogArgument / pow2z q11EdgeS003G008082P06LogK) = q11EdgeS003G008082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P06LogArgument = N3.frac (799279167827995022246499646200721) (408046546151576629896168025000000) := rfl
  have hInt10 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (816093092303153259792336050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799279167827995022246499646200721 : Int) * 1 * (816093092303153259792336050000000 : Int) = (799279167827995022246499646200721 : Int) * 408046546151576629896168025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P06LogArgument / pow2z q11EdgeS003G008082P06LogK) = N3.frac (799279167827995022246499646200721) (816093092303153259792336050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (816093092303153259792336050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1076858445629 : Int)-1) * 816093092303153259792336050000000 < (799279167827995022246499646200721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683947389637889442333551334826495 rfl
  have hInt18 : (799279167827995022246499646200721 : Int) * 1099511627776 ≤ (1076858445629 : Int) * 816093092303153259792336050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132145702665263817458784715173504 rfl
  have hBridge19 : (rup (q11EdgeS003G008082P06LogArgument / pow2z q11EdgeS003G008082P06LogK)) = N3.frac (1076858445629) 1099511627776 := root129_rup_cert (1076858445629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P06LogUp = N3.frac (1076858445629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1076858445629 : Int) * 1099511627776 = (1076858445629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082P06LogArgument / pow2z q11EdgeS003G008082P06LogK)) = q11EdgeS003G008082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P06LogY_exact : logCoordinate q11EdgeS003G008082P06LogDown = q11EdgeS003G008082P06LogY := by
  have hBridge1 : q11EdgeS003G008082P06LogDown = N3.frac (269214611407) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((269214611407 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-5663295537 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082P06LogDown - (1 : Rat)) = N3.frac (-5663295537) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((269214611407 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (544092518351 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082P06LogDown + (1 : Rat)) = N3.frac (544092518351) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-5663295537 : Int) * 274877906944 * (544092518351 : Int) = (-5663295537 : Int) * 274877906944 * (544092518351 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082P06LogDown - (1 : Rat)) / (q11EdgeS003G008082P06LogDown + (1 : Rat))) = N3.frac (-5663295537) (544092518351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082P06LogDown = ((q11EdgeS003G008082P06LogDown - (1 : Rat)) / (q11EdgeS003G008082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082P06LogDown = N3.frac (-5663295537) (544092518351) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt23 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-5663295537 : Int) * 544092518351 = (-5663295537 : Int) * 544092518351 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082P06LogDown = q11EdgeS003G008082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082P06LogH0 : Rat := ((875394785257868302789558039466185521635413715108120385299263778800927627380110820830429387266373244857607898619559625612 : Rat) / 875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385)
def q11EdgeS003G008082P06LogH1 : Rat := ((2957133932197760647793346134232305913858872499990749655733649693165258162890104429150143493692449 : Rat) / 8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155)
def q11EdgeS003G008082P06LogH2 : Rat := ((1997840715941231909908870425562790381333624252085063277479760147578515552 : Rat) / 9988430545415011050068292921846804151774993443133601947543556840021076385)
def q11EdgeS003G008082P06LogH3 : Rat := ((964096040370068391583769425398896510932230335095 : Rat) / 6748103601600627548255045725765898272358268196877)
def q11EdgeS003G008082P06LogH4 : Rat := ((3256692010027920626416532 : Rat) / 29307630184027793904160899)
def q11EdgeS003G008082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P06LogP1 : Rat := ((32072916339404118369 : Rat) / 296036668525533271759201)
def q11EdgeS003G008082P06LogP2 : Rat := ((1028671962514415672201143573838163220161 : Rat) / 87637709111696461665649944490466211329328158401)
def q11EdgeS003G008082P06LogP3 : Rat := ((32992509794415503171705080624276842866644900701066251237409 : Rat) / 25943975442636392337839721874926764030584398553593771292320926857197601)
def q11EdgeS003G008082P06LogP4 : Rat := ((1058166006463259401878021921293744857767847093349998145807255934136656956865921 : Rat) / 7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801)
def q11EdgeS003G008082P06LogP5 : Rat := ((33938469798497476394352152412373183222979088650982093124287235191562945227171893105704378346202849 : Rat) / 2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001)
def q11EdgeS003G008082P06LogP6 : Rat := ((1088505702534602907360008515237723726602254358872821515589112917026208052696657297137548450288286752273876223681033281 : Rat) / 673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201)
theorem q11EdgeS003G008082P06LogH6_exact : hsum (q11EdgeS003G008082P06LogY ^ 2) 6 0 = q11EdgeS003G008082P06LogH6 := by
  have hBridge1 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt2 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge6 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge8 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082P06LogH5_exact : hsum (q11EdgeS003G008082P06LogY ^ 2) 5 1 = q11EdgeS003G008082P06LogH5 := by
  have hBridge1 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt2 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge6 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge8 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32072916339404118369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 296036668525533271759201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH6)) = q11EdgeS003G008082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 5 0 q11EdgeS003G008082P06LogH6 q11EdgeS003G008082P06LogH5 q11EdgeS003G008082P06LogH6_exact hBridge32
theorem q11EdgeS003G008082P06LogH4_exact : hsum (q11EdgeS003G008082P06LogY ^ 2) 4 2 = q11EdgeS003G008082P06LogH4 := by
  have hBridge1 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt2 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge6 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge8 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P06LogH4 = N3.frac (3256692010027920626416532) (29307630184027793904160899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3256403353780865989351211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32072916339404118369 : Int) * (1 : Int) * (3256403353780865989351211 : Int) = (32072916339404118369 : Int) * 296036668525533271759201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH5) = N3.frac (32072916339404118369) (3256403353780865989351211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3256403353780865989351211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29307630184027793904160899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3256403353780865989351211 + (32072916339404118369 : Int) * 9) * (29307630184027793904160899 : Int) = (3256692010027920626416532 : Int) * 9 * 3256403353780865989351211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH5)) = N3.frac (3256692010027920626416532) (29307630184027793904160899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29307630184027793904160899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29307630184027793904160899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3256692010027920626416532 : Int) * 29307630184027793904160899 = (3256692010027920626416532 : Int) * 29307630184027793904160899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH5)) = q11EdgeS003G008082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 4 1 q11EdgeS003G008082P06LogH5 q11EdgeS003G008082P06LogH4 q11EdgeS003G008082P06LogH5_exact hBridge32
theorem q11EdgeS003G008082P06LogH3_exact : hsum (q11EdgeS003G008082P06LogY ^ 2) 3 3 = q11EdgeS003G008082P06LogH3 := by
  have hBridge1 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt2 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge6 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge8 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P06LogH3 = N3.frac (964096040370068391583769425398896510932230335095) (6748103601600627548255045725765898272358268196877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P06LogH4 = N3.frac (3256692010027920626416532) (29307630184027793904160899) := rfl
  have hInt19 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29307630184027793904160899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (964014800228661078322149389395128324622609742411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32072916339404118369 : Int) * (3256692010027920626416532 : Int) * (964014800228661078322149389395128324622609742411 : Int) = (11605734486759037374290857681169472802941812 : Int) * 296036668525533271759201 * 29307630184027793904160899 := rfl
  have hBridge23 : ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH4) = N3.frac (11605734486759037374290857681169472802941812) (964014800228661078322149389395128324622609742411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (964014800228661078322149389395128324622609742411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6748103601600627548255045725765898272358268196877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 964014800228661078322149389395128324622609742411 + (11605734486759037374290857681169472802941812 : Int) * 7) * (6748103601600627548255045725765898272358268196877 : Int) = (964096040370068391583769425398896510932230335095 : Int) * 7 * 964014800228661078322149389395128324622609742411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH4)) = N3.frac (964096040370068391583769425398896510932230335095) (6748103601600627548255045725765898272358268196877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6748103601600627548255045725765898272358268196877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6748103601600627548255045725765898272358268196877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (964096040370068391583769425398896510932230335095 : Int) * 6748103601600627548255045725765898272358268196877 = (964096040370068391583769425398896510932230335095 : Int) * 6748103601600627548255045725765898272358268196877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH4)) = q11EdgeS003G008082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 3 2 q11EdgeS003G008082P06LogH4 q11EdgeS003G008082P06LogH3 q11EdgeS003G008082P06LogH4_exact hBridge32
theorem q11EdgeS003G008082P06LogH2_exact : hsum (q11EdgeS003G008082P06LogY ^ 2) 2 4 = q11EdgeS003G008082P06LogH2 := by
  have hBridge1 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt2 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge6 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge8 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P06LogH2 = N3.frac (1997840715941231909908870425562790381333624252085063277479760147578515552) (9988430545415011050068292921846804151774993443133601947543556840021076385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P06LogH3 = N3.frac (964096040370068391583769425398896510932230335095) (6748103601600627548255045725765898272358268196877) := rfl
  have hInt19 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6748103601600627548255045725765898272358268196877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1997686109083002210013658584369360830354998688626720389508711368004215277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32072916339404118369 : Int) * (964096040370068391583769425398896510932230335095 : Int) * (1997686109083002210013658584369360830354998688626720389508711368004215277 : Int) = (30921371645939979042368238685910195725112691668577594209755914860055 : Int) * 296036668525533271759201 * 6748103601600627548255045725765898272358268196877 := rfl
  have hBridge23 : ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH3) = N3.frac (30921371645939979042368238685910195725112691668577594209755914860055) (1997686109083002210013658584369360830354998688626720389508711368004215277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1997686109083002210013658584369360830354998688626720389508711368004215277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9988430545415011050068292921846804151774993443133601947543556840021076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1997686109083002210013658584369360830354998688626720389508711368004215277 + (30921371645939979042368238685910195725112691668577594209755914860055 : Int) * 5) * (9988430545415011050068292921846804151774993443133601947543556840021076385 : Int) = (1997840715941231909908870425562790381333624252085063277479760147578515552 : Int) * 5 * 1997686109083002210013658584369360830354998688626720389508711368004215277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH3)) = N3.frac (1997840715941231909908870425562790381333624252085063277479760147578515552) (9988430545415011050068292921846804151774993443133601947543556840021076385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9988430545415011050068292921846804151774993443133601947543556840021076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9988430545415011050068292921846804151774993443133601947543556840021076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1997840715941231909908870425562790381333624252085063277479760147578515552 : Int) * 9988430545415011050068292921846804151774993443133601947543556840021076385 = (1997840715941231909908870425562790381333624252085063277479760147578515552 : Int) * 9988430545415011050068292921846804151774993443133601947543556840021076385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH3)) = q11EdgeS003G008082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 2 3 q11EdgeS003G008082P06LogH3 q11EdgeS003G008082P06LogH2 q11EdgeS003G008082P06LogH3_exact hBridge32
theorem q11EdgeS003G008082P06LogH1_exact : hsum (q11EdgeS003G008082P06LogY ^ 2) 1 5 = q11EdgeS003G008082P06LogH1 := by
  have hBridge1 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt2 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge6 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge8 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P06LogH1 = N3.frac (2957133932197760647793346134232305913858872499990749655733649693165258162890104429150143493692449) (8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P06LogH2 = N3.frac (1997840715941231909908870425562790381333624252085063277479760147578515552) (9988430545415011050068292921846804151774993443133601947543556840021076385) := rfl
  have hInt19 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9988430545415011050068292921846804151774993443133601947543556840021076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2956941702463335132716889877184668864367231745964827318394386470313458076076601058050746547568385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32072916339404118369 : Int) * (1997840715941231909908870425562790381333624252085063277479760147578515552 : Int) * (2956941702463335132716889877184668864367231745964827318394386470313458076076601058050746547568385 : Int) = (64076578141838358818752349212349830546918008640779113087740950600028937834457033132315374688 : Int) * 296036668525533271759201 * 9988430545415011050068292921846804151774993443133601947543556840021076385 := rfl
  have hBridge23 : ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH2) = N3.frac (64076578141838358818752349212349830546918008640779113087740950600028937834457033132315374688) (2956941702463335132716889877184668864367231745964827318394386470313458076076601058050746547568385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2956941702463335132716889877184668864367231745964827318394386470313458076076601058050746547568385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2956941702463335132716889877184668864367231745964827318394386470313458076076601058050746547568385 + (64076578141838358818752349212349830546918008640779113087740950600028937834457033132315374688 : Int) * 3) * (8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155 : Int) = (2957133932197760647793346134232305913858872499990749655733649693165258162890104429150143493692449 : Int) * 3 * 2956941702463335132716889877184668864367231745964827318394386470313458076076601058050746547568385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH2)) = N3.frac (2957133932197760647793346134232305913858872499990749655733649693165258162890104429150143493692449) (8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2957133932197760647793346134232305913858872499990749655733649693165258162890104429150143493692449 : Int) * 8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155 = (2957133932197760647793346134232305913858872499990749655733649693165258162890104429150143493692449 : Int) * 8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH2)) = q11EdgeS003G008082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 1 4 q11EdgeS003G008082P06LogH2 q11EdgeS003G008082P06LogH1 q11EdgeS003G008082P06LogH2_exact hBridge32
theorem q11EdgeS003G008082P06LogH0_exact : hsum (q11EdgeS003G008082P06LogY ^ 2) 0 6 = q11EdgeS003G008082P06LogH0 := by
  have hBridge1 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt2 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge6 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge8 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P06LogH0 = N3.frac (875394785257868302789558039466185521635413715108120385299263778800927627380110820830429387266373244857607898619559625612) (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P06LogH1 = N3.frac (2957133932197760647793346134232305913858872499990749655733649693165258162890104429150143493692449) (8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155) := rfl
  have hInt19 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32072916339404118369 : Int) * (2957133932197760647793346134232305913858872499990749655733649693165258162890104429150143493692449 : Int) * (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 : Int) = (31614636403930635933805583714180147351689657626029598011037870847328246390710149461118996823730307672603721759165227 : Int) * 296036668525533271759201 * 8870825107390005398150669631554006593101695237894481955183159410940374228229803174152239642705155 := rfl
  have hBridge23 : ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH1) = N3.frac (31614636403930635933805583714180147351689657626029598011037870847328246390710149461118996823730307672603721759165227) (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 + (31614636403930635933805583714180147351689657626029598011037870847328246390710149461118996823730307672603721759165227 : Int) * 1) * (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 : Int) = (875394785257868302789558039466185521635413715108120385299263778800927627380110820830429387266373244857607898619559625612 : Int) * 1 * 875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH1)) = N3.frac (875394785257868302789558039466185521635413715108120385299263778800927627380110820830429387266373244857607898619559625612) (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (875394785257868302789558039466185521635413715108120385299263778800927627380110820830429387266373244857607898619559625612 : Int) * 875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 = (875394785257868302789558039466185521635413715108120385299263778800927627380110820830429387266373244857607898619559625612 : Int) * 875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P06LogY ^ 2) * q11EdgeS003G008082P06LogH1)) = q11EdgeS003G008082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 0 5 q11EdgeS003G008082P06LogH1 q11EdgeS003G008082P06LogH0 q11EdgeS003G008082P06LogH1_exact hBridge32
theorem q11EdgeS003G008082P06LogP0_exact : (q11EdgeS003G008082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P06LogP0 := by
  have hBridge1 : q11EdgeS003G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082P06LogP1_exact : (q11EdgeS003G008082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P06LogP1 := by
  have hBridge1 : q11EdgeS003G008082P06LogP1 = N3.frac (32072916339404118369) (296036668525533271759201) := rfl
  have hBridge2 : q11EdgeS003G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt4 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge8 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge10 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32072916339404118369 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 1 * 296036668525533271759201 := rfl
  have hBridge15 : (q11EdgeS003G008082P06LogP0 * (q11EdgeS003G008082P06LogY ^ 2)) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32072916339404118369 : Int) * 296036668525533271759201 = (32072916339404118369 : Int) * 296036668525533271759201 := rfl
  have hBridge19 : (q11EdgeS003G008082P06LogP0 * (q11EdgeS003G008082P06LogY ^ 2)) = q11EdgeS003G008082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 0 q11EdgeS003G008082P06LogP0 q11EdgeS003G008082P06LogP1 q11EdgeS003G008082P06LogP0_exact hBridge19
theorem q11EdgeS003G008082P06LogP2_exact : (q11EdgeS003G008082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P06LogP2 := by
  have hBridge1 : q11EdgeS003G008082P06LogP2 = N3.frac (1028671962514415672201143573838163220161) (87637709111696461665649944490466211329328158401) := rfl
  have hBridge2 : q11EdgeS003G008082P06LogP1 = N3.frac (32072916339404118369) (296036668525533271759201) := rfl
  have hBridge3 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt4 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge8 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge10 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge9.trans hBridge8
  have hInt11 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87637709111696461665649944490466211329328158401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32072916339404118369 : Int) * (32072916339404118369 : Int) * (87637709111696461665649944490466211329328158401 : Int) = (1028671962514415672201143573838163220161 : Int) * 296036668525533271759201 * 296036668525533271759201 := rfl
  have hBridge15 : (q11EdgeS003G008082P06LogP1 * (q11EdgeS003G008082P06LogY ^ 2)) = N3.frac (1028671962514415672201143573838163220161) (87637709111696461665649944490466211329328158401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87637709111696461665649944490466211329328158401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87637709111696461665649944490466211329328158401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1028671962514415672201143573838163220161 : Int) * 87637709111696461665649944490466211329328158401 = (1028671962514415672201143573838163220161 : Int) * 87637709111696461665649944490466211329328158401 := rfl
  have hBridge19 : (q11EdgeS003G008082P06LogP1 * (q11EdgeS003G008082P06LogY ^ 2)) = q11EdgeS003G008082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 1 q11EdgeS003G008082P06LogP1 q11EdgeS003G008082P06LogP2 q11EdgeS003G008082P06LogP1_exact hBridge19
theorem q11EdgeS003G008082P06LogP3_exact : (q11EdgeS003G008082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P06LogP3 := by
  have hBridge1 : q11EdgeS003G008082P06LogP3 = N3.frac (32992509794415503171705080624276842866644900701066251237409) (25943975442636392337839721874926764030584398553593771292320926857197601) := rfl
  have hBridge2 : q11EdgeS003G008082P06LogP2 = N3.frac (1028671962514415672201143573838163220161) (87637709111696461665649944490466211329328158401) := rfl
  have hBridge3 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt4 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge8 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge10 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge9.trans hBridge8
  have hInt11 : (87637709111696461665649944490466211329328158401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25943975442636392337839721874926764030584398553593771292320926857197601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1028671962514415672201143573838163220161 : Int) * (32072916339404118369 : Int) * (25943975442636392337839721874926764030584398553593771292320926857197601 : Int) = (32992509794415503171705080624276842866644900701066251237409 : Int) * 87637709111696461665649944490466211329328158401 * 296036668525533271759201 := rfl
  have hBridge15 : (q11EdgeS003G008082P06LogP2 * (q11EdgeS003G008082P06LogY ^ 2)) = N3.frac (32992509794415503171705080624276842866644900701066251237409) (25943975442636392337839721874926764030584398553593771292320926857197601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25943975442636392337839721874926764030584398553593771292320926857197601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25943975442636392337839721874926764030584398553593771292320926857197601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32992509794415503171705080624276842866644900701066251237409 : Int) * 25943975442636392337839721874926764030584398553593771292320926857197601 = (32992509794415503171705080624276842866644900701066251237409 : Int) * 25943975442636392337839721874926764030584398553593771292320926857197601 := rfl
  have hBridge19 : (q11EdgeS003G008082P06LogP2 * (q11EdgeS003G008082P06LogY ^ 2)) = q11EdgeS003G008082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 2 q11EdgeS003G008082P06LogP2 q11EdgeS003G008082P06LogP3 q11EdgeS003G008082P06LogP2_exact hBridge19
theorem q11EdgeS003G008082P06LogP4_exact : (q11EdgeS003G008082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P06LogP4 := by
  have hBridge1 : q11EdgeS003G008082P06LogP4 = N3.frac (1058166006463259401878021921293744857767847093349998145807255934136656956865921) (7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801) := rfl
  have hBridge2 : q11EdgeS003G008082P06LogP3 = N3.frac (32992509794415503171705080624276842866644900701066251237409) (25943975442636392337839721874926764030584398553593771292320926857197601) := rfl
  have hBridge3 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt4 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge8 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge10 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge9.trans hBridge8
  have hInt11 : (25943975442636392337839721874926764030584398553593771292320926857197601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32992509794415503171705080624276842866644900701066251237409 : Int) * (32072916339404118369 : Int) * (7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801 : Int) = (1058166006463259401878021921293744857767847093349998145807255934136656956865921 : Int) * 25943975442636392337839721874926764030584398553593771292320926857197601 * 296036668525533271759201 := rfl
  have hBridge15 : (q11EdgeS003G008082P06LogP3 * (q11EdgeS003G008082P06LogY ^ 2)) = N3.frac (1058166006463259401878021921293744857767847093349998145807255934136656956865921) (7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1058166006463259401878021921293744857767847093349998145807255934136656956865921 : Int) * 7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801 = (1058166006463259401878021921293744857767847093349998145807255934136656956865921 : Int) * 7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801 := rfl
  have hBridge19 : (q11EdgeS003G008082P06LogP3 * (q11EdgeS003G008082P06LogY ^ 2)) = q11EdgeS003G008082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 3 q11EdgeS003G008082P06LogP3 q11EdgeS003G008082P06LogP4 q11EdgeS003G008082P06LogP3_exact hBridge19
theorem q11EdgeS003G008082P06LogP5_exact : (q11EdgeS003G008082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P06LogP5 := by
  have hBridge1 : q11EdgeS003G008082P06LogP5 = N3.frac (33938469798497476394352152412373183222979088650982093124287235191562945227171893105704378346202849) (2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001) := rfl
  have hBridge2 : q11EdgeS003G008082P06LogP4 = N3.frac (1058166006463259401878021921293744857767847093349998145807255934136656956865921) (7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801) := rfl
  have hBridge3 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt4 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge8 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge10 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge9.trans hBridge8
  have hInt11 : (7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1058166006463259401878021921293744857767847093349998145807255934136656956865921 : Int) * (32072916339404118369 : Int) * (2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001 : Int) = (33938469798497476394352152412373183222979088650982093124287235191562945227171893105704378346202849 : Int) * 7680368058346325020043869810869269777577225314194356671154250572242748249549613137794146876801 * 296036668525533271759201 := rfl
  have hBridge15 : (q11EdgeS003G008082P06LogP4 * (q11EdgeS003G008082P06LogY ^ 2)) = N3.frac (33938469798497476394352152412373183222979088650982093124287235191562945227171893105704378346202849) (2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33938469798497476394352152412373183222979088650982093124287235191562945227171893105704378346202849 : Int) * 2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001 = (33938469798497476394352152412373183222979088650982093124287235191562945227171893105704378346202849 : Int) * 2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001 := rfl
  have hBridge19 : (q11EdgeS003G008082P06LogP4 * (q11EdgeS003G008082P06LogY ^ 2)) = q11EdgeS003G008082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 4 q11EdgeS003G008082P06LogP4 q11EdgeS003G008082P06LogP5 q11EdgeS003G008082P06LogP4_exact hBridge19
theorem q11EdgeS003G008082P06LogP6_exact : (q11EdgeS003G008082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P06LogP6 := by
  have hBridge1 : q11EdgeS003G008082P06LogP6 = N3.frac (1088505702534602907360008515237723726602254358872821515589112917026208052696657297137548450288286752273876223681033281) (673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201) := rfl
  have hBridge2 : q11EdgeS003G008082P06LogP5 = N3.frac (33938469798497476394352152412373183222979088650982093124287235191562945227171893105704378346202849) (2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001) := rfl
  have hBridge3 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hInt4 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge8 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge10 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge9.trans hBridge8
  have hInt11 : (2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33938469798497476394352152412373183222979088650982093124287235191562945227171893105704378346202849 : Int) * (32072916339404118369 : Int) * (673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201 : Int) = (1088505702534602907360008515237723726602254358872821515589112917026208052696657297137548450288286752273876223681033281 : Int) * 2273670573042764602996426581512912575293667598572712612211046080337870906840831456314203294206622115714117649085196001 * 296036668525533271759201 := rfl
  have hBridge15 : (q11EdgeS003G008082P06LogP5 * (q11EdgeS003G008082P06LogY ^ 2)) = N3.frac (1088505702534602907360008515237723726602254358872821515589112917026208052696657297137548450288286752273876223681033281) (673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1088505702534602907360008515237723726602254358872821515589112917026208052696657297137548450288286752273876223681033281 : Int) * 673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201 = (1088505702534602907360008515237723726602254358872821515589112917026208052696657297137548450288286752273876223681033281 : Int) * 673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201 := rfl
  have hBridge19 : (q11EdgeS003G008082P06LogP5 * (q11EdgeS003G008082P06LogY ^ 2)) = q11EdgeS003G008082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06LogY ^ 2) 5 q11EdgeS003G008082P06LogP5 q11EdgeS003G008082P06LogP6 q11EdgeS003G008082P06LogP5_exact hBridge19
def q11EdgeS003G008082P06LogPositive : QI := ⟨((184808396453 : Rat) / 274877906944), ((369616792907 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082P06LogPositive_exact : logPos q11EdgeS003G008082P06LogArgument q11EdgeS003G008082P06LogK = q11EdgeS003G008082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082P06LogArgument q11EdgeS003G008082P06LogK q11EdgeS003G008082P06LogDown q11EdgeS003G008082P06LogUp q11EdgeS003G008082P06LogY q11EdgeS003G008082P06LogH0 q11EdgeS003G008082P06LogP6 q11EdgeS003G008082P06LogPositive
    q11EdgeS003G008082P06LogDown_exact q11EdgeS003G008082P06LogUp_exact q11EdgeS003G008082P06LogY_exact q11EdgeS003G008082P06LogH0_exact q11EdgeS003G008082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P06LogDown = N3.frac (269214611407) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G008082P06LogUp = N3.frac (1076858445629) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082P06LogY = N3.frac (-5663295537) (544092518351) := rfl
  have hBridge7 : q11EdgeS003G008082P06LogH0 = N3.frac (875394785257868302789558039466185521635413715108120385299263778800927627380110820830429387266373244857607898619559625612) (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385) := rfl
  have hBridge8 : q11EdgeS003G008082P06LogP6 = N3.frac (1088505702534602907360008515237723726602254358872821515589112917026208052696657297137548450288286752273876223681033281) (673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (269214611407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269214611406 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (544092518351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544092518350 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-5663295537 : Int) * 1 < (0 : Int) * 544092518351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5663295536 rfl
  have hBridge16 : q11EdgeS003G008082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082P06LogY) = N3.frac (5663295537) (544092518351) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5663295537) (544092518351))
  have hInt18 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-5663295537 : Int) * (875394785257868302789558039466185521635413715108120385299263778800927627380110820830429387266373244857607898619559625612 : Int) * (476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 : Int) = (-4957619380463958953321868695111318327091855433920407650524040967869048643601780614174377382699296227778299012748100488633830493644 : Int) * 544092518351 * 875363170621464372153624233882471341488062025450494355701252740930080299133720110680968268269549514549935294897800460385 := rfl
  have hBridge22 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0) = N3.frac (-4957619380463958953321868695111318327091855433920407650524040967869048643601780614174377382699296227778299012748100488633830493644) (476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4957619380463958953321868695111318327091855433920407650524040967869048643601780614174377382699296227778299012748100488633830493644 : Int) * (476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 : Int) = (-9915238760927917906643737390222636654183710867840815301048081935738097287203561228348754765398592455556598025496200977267660987288 : Int) * 1 * 476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) = N3.frac (-9915238760927917906643737390222636654183710867840815301048081935738097287203561228348754765398592455556598025496200977267660987288) (476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366223157965942987639177333211253186578864786248429305666969340746757606263967308797329122071234059281994175983819913511159121631790707520826068100593551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5663295537 : Int) * (1088505702534602907360008515237723726602254358872821515589112917026208052696657297137548450288286752273876223681033281 : Int) * (366223157965942987639177333211253186578864786248429305666969340746757606263967308797329122071234059281994175983819913511159121631790707520826068100593551 : Int) = (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897 : Int) * 544092518351 * 673089861768120189733186418518081429818555608923327056180694519359911194310226628763234666232515058099698754892317138137811713384779160155201 := rfl
  have hBridge32 : ((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) = N3.frac (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897) (366223157965942987639177333211253186578864786248429305666969340746757606263967308797329122071234059281994175983819913511159121631790707520826068100593551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (544092518351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-5663295537 : Int) * (-5663295537 : Int) * (296036668525533271759201 : Int) = (32072916339404118369 : Int) * 544092518351 * 544092518351 := rfl
  have hBridge37 : (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) = N3.frac (32072916339404118369) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082P06LogY ^ 2) = (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogY) := pow_two q11EdgeS003G008082P06LogY
  have hBridge39 : (q11EdgeS003G008082P06LogY ^ 2) = N3.frac (32072916339404118369) (296036668525533271759201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 296036668525533271759201 - (32072916339404118369 : Int) * 1) * (296036668525533271759201 : Int) = (296004595609193867640832 : Int) * 1 * 296036668525533271759201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2)) = N3.frac (296004595609193867640832) (296036668525533271759201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (366223157965942987639177333211253186578864786248429305666969340746757606263967308797329122071234059281994175983819913511159121631790707520826068100593551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (296036668525533271759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (366183480973341035746436083737633125060839385061728317588568700711777895499177571403309149714155394374997862310028308743080478282916692213687234731180032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (296004595609193867640832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897 : Int) * 296036668525533271759201 * (366183480973341035746436083737633125060839385061728317588568700711777895499177571403309149714155394374997862310028308743080478282916692213687234731180032 : Int) = (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897 : Int) * 366223157965942987639177333211253186578864786248429305666969340746757606263967308797329122071234059281994175983819913511159121631790707520826068100593551 * (296004595609193867640832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))) = N3.frac (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897) (366183480973341035746436083737633125060839385061728317588568700711777895499177571403309149714155394374997862310028308743080478282916692213687234731180032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (366183480973341035746436083737633125060839385061728317588568700711777895499177571403309149714155394374997862310028308743080478282916692213687234731180032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (183091740486670517873218041868816562530419692530864158794284350355888947749588785701654574857077697187498931155014154371540239141458346106843617365590016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897 : Int) * (183091740486670517873218041868816562530419692530864158794284350355888947749588785701654574857077697187498931155014154371540239141458346106843617365590016 : Int) = (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897 : Int) * 1 * 366183480973341035746436083737633125060839385061728317588568700711777895499177571403309149714155394374997862310028308743080478282916692213687234731180032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2)))) = N3.frac (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897) (183091740486670517873218041868816562530419692530864158794284350355888947749588785701654574857077697187498931155014154371540239141458346106843617365590016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G008082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G008082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G008082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G008082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1076858445629 : Int) * 274877906944 - (269214611407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G008082P06LogUp - q11EdgeS003G008082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076858445628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (269214611407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1076858445628 : Int) = (1 : Int) * 1099511627776 * (269214611407 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082P06LogUp - q11EdgeS003G008082P06LogDown) / q11EdgeS003G008082P06LogDown) = N3.frac (1) (1076858445628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (183091740486670517873218041868816562530419692530864158794284350355888947749588785701654574857077697187498931155014154371540239141458346106843617365590016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9915238760927917906643737390222636654183710867840815301048081935738097287203561228348754765398592455556598025496200977267660987288 : Int) * 183091740486670517873218041868816562530419692530864158794284350355888947749588785701654574857077697187498931155014154371540239141458346106843617365590016 - (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897 : Int) * 476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135) * (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 : Int) = (-209639731414076629535807224686908321314381398595379236101726447337925450302530637452075205575817932347784845243874538234251391956668026899050928717303879 : Int) * 476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 * 183091740486670517873218041868816562530419692530864158794284350355888947749588785701654574857077697187498931155014154371540239141458346106843617365590016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))))) = N3.frac (-209639731414076629535807224686908321314381398595379236101726447337925450302530637452075205575817932347784845243874538234251391956668026899050928717303879) (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-209639731414076629535807224686908321314381398595379236101726447337925450302530637452075205575817932347784845243874538234251391956668026899050928717303879 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880) * (960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 : Int) = (645674140186701829785809399135203135535275171587146410476685128772719492933958337420772300067153382721013811545449472576383782037173429231676824374973465170468852566121 : Int) * 10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))))) + ((q11EdgeS003G008082P06LogK : Rat) * L2.lo)) = N3.frac (645674140186701829785809399135203135535275171587146410476685128772719492933958337420772300067153382721013811545449472576383782037173429231676824374973465170468852566121) (960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (183091740486670517873218041868816562530419692530864158794284350355888947749588785701654574857077697187498931155014154371540239141458346106843617365590016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9915238760927917906643737390222636654183710867840815301048081935738097287203561228348754765398592455556598025496200977267660987288 : Int) * 183091740486670517873218041868816562530419692530864158794284350355888947749588785701654574857077697187498931155014154371540239141458346106843617365590016 + (6164529487163266233319160676627797274905555284743246439833399108783575376870440085697561013638920727528867819263209491835766897 : Int) * 476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135) * (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 : Int) = (-209639731414076629535806546588664733355095733487704807044026207726844128545422255778173239382526476599375418512163037952971363781207907946006826782945209 : Int) * 476278551975148647980488486864856854345824975229849329271405778418188763964317178723582478609898560259763810945044093661561861025135 * 183091740486670517873218041868816562530419692530864158794284350355888947749588785701654574857077697187498931155014154371540239141458346106843617365590016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))))) = N3.frac (-209639731414076629535806546588664733355095733487704807044026207726844128545422255778173239382526476599375418512163037952971363781207907946006826782945209) (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1076858445628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-209639731414076629535806546588664733355095733487704807044026207726844128545422255778173239382526476599375418512163037952971363781207907946006826782945209 : Int) * 1076858445628 + (1 : Int) * 10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880) * (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 : Int) = (-209639731404725311572288833912939867082231341436793932791444662802372250482558057594029670954692082224115378017565685574944889561530792127109218284728249 : Int) * 10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 * 1076858445628 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))))) + ((q11EdgeS003G008082P06LogUp - q11EdgeS003G008082P06LogDown) / q11EdgeS003G008082P06LogDown)) = N3.frac (-209639731404725311572288833912939867082231341436793932791444662802372250482558057594029670954692082224115378017565685574944889561530792127109218284728249) (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-209639731404725311572288833912939867082231341436793932791444662802372250482558057594029670954692082224115378017565685574944889561530792127109218284728249 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880) * (960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 : Int) = (645674140187593640963405342252414985960535434025097518860765526152094066503605002910695722570372341893955064143587149388042540544774500900528335718486557119538485950359 : Int) * 10070045726766878483026992302784910939173083089197528733685639269573892126227383213591001617139273345312441213525778490434713152780209035876398955107450880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))))) + ((q11EdgeS003G008082P06LogUp - q11EdgeS003G008082P06LogDown) / q11EdgeS003G008082P06LogDown)) + ((q11EdgeS003G008082P06LogK : Rat) * L2.hi)) = N3.frac (645674140187593640963405342252414985960535434025097518860765526152094066503605002910695722570372341893955064143587149388042540544774500900528335718486557119538485950359) (960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (739233585812 : Int) * 960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 ≤ (645674140186701829785809399135203135535275171587146410476685128772719492933958337420772300067153382721013811545449472576383782037173429231676824374973465170468852566121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 873371896454239969423833094808626948852582076442932190366403853032962962044776866235265387516595141562132445405682754844883740940903240713366630133449410082655380176896 rfl
  have hInt115 : (645674140186701829785809399135203135535275171587146410476685128772719492933958337420772300067153382721013811545449472576383782037173429231676824374973465170468852566121 : Int) * 1099511627776 < ((739233585812 : Int)+1) * 960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86982501011168211101659792953911096951735692531136330531045570716378251775431036061850092633558337566937952307575844477884771096393916180973785354550589917344619823103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))))) + ((q11EdgeS003G008082P06LogK : Rat) * L2.lo))) = N3.frac (739233585812) 1099511627776 := root129_rdn_cert (739233585812 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((739233585814 : Int)-1) * 960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 < (645674140187593640963405342252414985960535434025097518860765526152094066503605002910695722570372341893955064143587149388042540544774500900528335718486557119538485950359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893574258536178628117845430761037884648837685152502396918016423671693826220835766041416307351565000231808265034355496861858008364568157562834641933762501157730421571583 rfl
  have hInt119 : (645674140187593640963405342252414985960535434025097518860765526152094066503605002910695722570372341893955064143587149388042540544774500900528335718486557119538485950359 : Int) * 1099511627776 ≤ (739233585814 : Int) * 960354397465408180525492887762538045804317768974068520897449423749341213820207902297115480150153479129070397713258599322768512037297156894340415488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66780138929229552407647457001500161155480083821566123979433000077647387599372136255699172798588478897262132678903102460910503672728999331505773554237498842269578428416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))))) + ((q11EdgeS003G008082P06LogUp - q11EdgeS003G008082P06LogDown) / q11EdgeS003G008082P06LogDown)) + ((q11EdgeS003G008082P06LogK : Rat) * L2.hi))) = N3.frac (739233585814) 1099511627776 := root129_rup_cert (739233585814 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082P06LogPositive.lo = N3.frac (184808396453) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G008082P06LogPositive.hi = N3.frac (369616792907) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (739233585812 : Int) * 274877906944 = (184808396453 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))))) + ((q11EdgeS003G008082P06LogK : Rat) * L2.lo))) = q11EdgeS003G008082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (739233585814 : Int) * 549755813888 = (369616792907 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082P06LogY * q11EdgeS003G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P06LogY) * q11EdgeS003G008082P06LogP6) / ((1 : Rat) - (q11EdgeS003G008082P06LogY ^ 2))))) + ((q11EdgeS003G008082P06LogUp - q11EdgeS003G008082P06LogDown) / q11EdgeS003G008082P06LogDown)) + ((q11EdgeS003G008082P06LogK : Rat) * L2.hi))) = q11EdgeS003G008082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082P06LogValue : QI := ⟨((184808396453 : Rat) / 274877906944), ((369616792907 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082P06LogValue_exact : logI q11EdgeS003G008082P06LogArgument = q11EdgeS003G008082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082P06LogArgument q11EdgeS003G008082P06LogK q11EdgeS003G008082P06LogPositive q11EdgeS003G008082P06LogValue q11EdgeS003G008082P06LogK_exact q11EdgeS003G008082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P06LogArgument = N3.frac (799279167827995022246499646200721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (799279167827995022246499646200721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799279167827995022246499646200720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P06LogPositive.lo = N3.frac (184808396453) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G008082P06LogPositive.hi = N3.frac (369616792907) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G008082P06LogValue.lo = N3.frac (184808396453) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G008082P06LogValue.hi = N3.frac (369616792907) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (184808396453 : Int) * 274877906944 = (184808396453 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G008082P06LogPositive.lo = q11EdgeS003G008082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369616792907 : Int) * 549755813888 = (369616792907 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G008082P06LogPositive.hi = q11EdgeS003G008082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082P06AtanMagnitude : Rat := ((27897773629867689 : Rat) / 4581854900000000)
def q11EdgeS003G008082P06AtanReduced : Rat := ((4581854900000000 : Rat) / 27897773629867689)
def q11EdgeS003G008082P06AtanRatio : Rat := ((-9570354029867689 : Rat) / 116172949419470756)
def q11EdgeS003G008082P06AtanDown : Rat := ((-45289009147 : Rat) / 549755813888)
def q11EdgeS003G008082P06AtanUp : Rat := ((-90578018293 : Rat) / 1099511627776)
def q11EdgeS003G008082P06AtanIndex : Nat := 1
theorem q11EdgeS003G008082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082P06AtanArgument = q11EdgeS003G008082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082P06AtanArgument = N3.frac (27897773629867689) (4581854900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (0 : Int) * 4581854900000000 ≤ (27897773629867689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27897773629867689 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082P06AtanMagnitude = N3.frac (27897773629867689) (4581854900000000) := rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27897773629867689 : Int) * 4581854900000000 = (27897773629867689 : Int) * 4581854900000000 := rfl
  have hBridge11 : q11EdgeS003G008082P06AtanArgument = q11EdgeS003G008082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082P06AtanMagnitude = q11EdgeS003G008082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G008082P06AtanMagnitude = N3.frac (27897773629867689) (4581854900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (1 : Int) * 4581854900000000 < (27897773629867689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23315918729867688 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4581854900000000 * (27897773629867689 : Int) = (4581854900000000 : Int) * 1 * (27897773629867689 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082P06AtanMagnitude) = N3.frac (4581854900000000) (27897773629867689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082P06AtanReduced = N3.frac (4581854900000000) (27897773629867689) := rfl
  have hInt14 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4581854900000000 : Int) * 27897773629867689 = (4581854900000000 : Int) * 27897773629867689 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082P06AtanMagnitude) = q11EdgeS003G008082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082P06AtanIndex_exact : atIdx q11EdgeS003G008082P06AtanReduced = q11EdgeS003G008082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G008082P06AtanReduced = N3.frac (4581854900000000) (27897773629867689) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27897773629867689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27897773629867688 rfl
  have hInt12 : (1 : Int) * 27897773629867689 ≤ (4581854900000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8757065570132311 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G008082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27897773629867689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27897773629867688 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4581854900000000 : Int) * 8 < (3 : Int) * 27897773629867689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47038481689603066 rfl
  have hBridge25 : q11EdgeS003G008082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G008082P06AtanIndex]
theorem q11EdgeS003G008082P06AtanRatio_exact : (q11EdgeS003G008082P06AtanReduced - (q11EdgeS003G008082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082P06AtanReduced * ((q11EdgeS003G008082P06AtanIndex : Rat) / 4)) = q11EdgeS003G008082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G008082P06AtanReduced = N3.frac (4581854900000000) (27897773629867689) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G008082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G008082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G008082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111591094519470756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4581854900000000 : Int) * 4 - (1 : Int) * 27897773629867689) * (111591094519470756 : Int) = (-9570354029867689 : Int) * 27897773629867689 * 4 := rfl
  have hBridge16 : (q11EdgeS003G008082P06AtanReduced - ((q11EdgeS003G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9570354029867689) (111591094519470756) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4581854900000000 : Int) * (1 : Int) * (27897773629867689 : Int) = (1145463725000000 : Int) * 27897773629867689 * 4 := rfl
  have hBridge22 : (q11EdgeS003G008082P06AtanReduced * ((q11EdgeS003G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1145463725000000) (27897773629867689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27897773629867689 + (1145463725000000 : Int) * 1) * (27897773629867689 : Int) = (29043237354867689 : Int) * 1 * 27897773629867689 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082P06AtanReduced * ((q11EdgeS003G008082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (29043237354867689) (27897773629867689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (111591094519470756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27897773629867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116172949419470756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29043237354867689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-9570354029867689 : Int) * 27897773629867689 * (116172949419470756 : Int) = (-9570354029867689 : Int) * 111591094519470756 * (29043237354867689 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P06AtanReduced - ((q11EdgeS003G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P06AtanReduced * ((q11EdgeS003G008082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9570354029867689) (116172949419470756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082P06AtanRatio = N3.frac (-9570354029867689) (116172949419470756) := rfl
  have hInt35 : (116172949419470756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (116172949419470756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9570354029867689 : Int) * 116172949419470756 = (-9570354029867689 : Int) * 116172949419470756 := rfl
  have hBridge38 : ((q11EdgeS003G008082P06AtanReduced - ((q11EdgeS003G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P06AtanReduced * ((q11EdgeS003G008082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082P06AtanDown_exact : rdn q11EdgeS003G008082P06AtanRatio = q11EdgeS003G008082P06AtanDown := by
  have hBridge1 : q11EdgeS003G008082P06AtanRatio = N3.frac (-9570354029867689) (116172949419470756) := rfl
  have hInt2 : 0 < (116172949419470756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-90578018294 : Int) * 116172949419470756 ≤ (-9570354029867689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12334762468680600 rfl
  have hInt4 : (-9570354029867689 : Int) * 1099511627776 < ((-90578018294 : Int)+1) * 116172949419470756 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103838186950790155 rfl
  have hBridge5 : (rdn q11EdgeS003G008082P06AtanRatio) = N3.frac (-90578018294) 1099511627776 := root129_rdn_cert (-90578018294 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90578018294 : Int) * 549755813888 = (-45289009147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082P06AtanRatio) = q11EdgeS003G008082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082P06AtanUp_exact : rup q11EdgeS003G008082P06AtanRatio = q11EdgeS003G008082P06AtanUp := by
  have hBridge1 : q11EdgeS003G008082P06AtanRatio = N3.frac (-9570354029867689) (116172949419470756) := rfl
  have hInt2 : 0 < (116172949419470756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-90578018293 : Int)-1) * 116172949419470756 < (-9570354029867689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12334762468680599 rfl
  have hInt4 : (-9570354029867689 : Int) * 1099511627776 ≤ (-90578018293 : Int) * 116172949419470756 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103838186950790156 rfl
  have hBridge5 : (rup q11EdgeS003G008082P06AtanRatio) = N3.frac (-90578018293) 1099511627776 := root129_rup_cert (-90578018293 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P06AtanUp = N3.frac (-90578018293) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90578018293 : Int) * 1099511627776 = (-90578018293 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082P06AtanRatio) = q11EdgeS003G008082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082P06AtanH0 : Rat := ((8718102652211834094541252268576022457048525847217714217308984531208896927658870457835386970042773067354549952499829569437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G008082P06AtanH1 : Rat := ((9597921180583884304577831874081800358172237830798091218398245350033801787207381302599721603369947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G008082P06AtanH2 : Rat := ((19039387021179357018964986242341994350217371364680807869678769504744326637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G008082P06AtanH3 : Rat := ((8995573718567151861278907748755128507393751079375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G008082P06AtanH4 : Rat := ((3306086154794576783433503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G008082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P06AtanP1 : Rat := ((2051094349517049667609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G008082P06AtanP2 : Rat := ((4206988030620769104037636841856577383776881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G008082P06AtanP3 : Rat := ((8628929378092120234192900188820829409253760730677692150068747529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G008082P06AtanP4 : Rat := ((17698748289786417280545680006882938453830920125401474123897785713743888077368390088161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G008082P06AtanP5 : Rat := ((36301802610705466821412616162988993716867097830407816575321934924512985055561165854413263072716095256077049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G008082P06AtanP6 : Rat := ((74458422212101264874279199254223358912775170513211155333112200192599972389469125737021085801091257218554274161475120922743605841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G008082P06AtanH6_exact : hsum (-q11EdgeS003G008082P06AtanDown ^ 2) 6 0 = q11EdgeS003G008082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge8 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (-2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082P06AtanH5_exact : hsum (-q11EdgeS003G008082P06AtanDown ^ 2) 5 1 = q11EdgeS003G008082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge8 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (-2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2051094349517049667609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH6)) = q11EdgeS003G008082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P06AtanDown ^ 2) 5 0 q11EdgeS003G008082P06AtanH6 q11EdgeS003G008082P06AtanH5 q11EdgeS003G008082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a5b1bb8d68d983d5 : q11EdgeS003G008082P06AtanH4 = N3.frac (3306086154794576783433503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanH4_exact : hsum (-q11EdgeS003G008082P06AtanDown ^ 2) 4 2 = q11EdgeS003G008082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge8 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (-2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P06AtanH4 = N3.frac (3306086154794576783433503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5b1bb8d68d983d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2051094349517049667609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2051094349517049667609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH5) = N3.frac (-2051094349517049667609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2051094349517049667609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306086154794576783433503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH5)) = N3.frac (3306086154794576783433503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306086154794576783433503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306086154794576783433503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH5)) = q11EdgeS003G008082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P06AtanDown ^ 2) 4 1 q11EdgeS003G008082P06AtanH5 q11EdgeS003G008082P06AtanH4 q11EdgeS003G008082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ab236ad006a66515 : q11EdgeS003G008082P06AtanH3 = N3.frac (8995573718567151861278907748755128507393751079375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanH3_exact : hsum (-q11EdgeS003G008082P06AtanDown ^ 2) 3 3 = q11EdgeS003G008082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge8 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (-2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P06AtanH3 = N3.frac (8995573718567151861278907748755128507393751079375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab236ad006a66515
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P06AtanH4 = N3.frac (3306086154794576783433503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5b1bb8d68d983d5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2051094349517049667609 : Int) * (3306086154794576783433503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6781094631115706443770307668124668103904504327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH4) = N3.frac (-6781094631115706443770307668124668103904504327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6781094631115706443770307668124668103904504327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8995573718567151861278907748755128507393751079375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH4)) = N3.frac (8995573718567151861278907748755128507393751079375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8995573718567151861278907748755128507393751079375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8995573718567151861278907748755128507393751079375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH4)) = q11EdgeS003G008082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P06AtanDown ^ 2) 3 2 q11EdgeS003G008082P06AtanH4 q11EdgeS003G008082P06AtanH3 q11EdgeS003G008082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f64ba817df970456 : q11EdgeS003G008082P06AtanH2 = N3.frac (19039387021179357018964986242341994350217371364680807869678769504744326637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanH2_exact : hsum (-q11EdgeS003G008082P06AtanDown ^ 2) 2 4 = q11EdgeS003G008082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge8 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (-2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P06AtanH2 = N3.frac (19039387021179357018964986242341994350217371364680807869678769504744326637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f64ba817df970456
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P06AtanH3 = N3.frac (8995573718567151861278907748755128507393751079375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab236ad006a66515
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2051094349517049667609 : Int) * (8995573718567151861278907748755128507393751079375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18450770424817159960831401577984040795420541235100732246349528725464375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH3) = N3.frac (-18450770424817159960831401577984040795420541235100732246349528725464375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18450770424817159960831401577984040795420541235100732246349528725464375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19039387021179357018964986242341994350217371364680807869678769504744326637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH3)) = N3.frac (19039387021179357018964986242341994350217371364680807869678769504744326637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19039387021179357018964986242341994350217371364680807869678769504744326637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19039387021179357018964986242341994350217371364680807869678769504744326637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH3)) = q11EdgeS003G008082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P06AtanDown ^ 2) 2 3 q11EdgeS003G008082P06AtanH3 q11EdgeS003G008082P06AtanH2 q11EdgeS003G008082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_788ea1f3682d2afa : q11EdgeS003G008082P06AtanH1 = N3.frac (9597921180583884304577831874081800358172237830798091218398245350033801787207381302599721603369947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanH1_exact : hsum (-q11EdgeS003G008082P06AtanDown ^ 2) 1 5 = q11EdgeS003G008082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge8 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (-2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P06AtanH1 = N3.frac (9597921180583884304577831874081800358172237830798091218398245350033801787207381302599721603369947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_788ea1f3682d2afa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P06AtanH2 = N3.frac (19039387021179357018964986242341994350217371364680807869678769504744326637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f64ba817df970456
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2051094349517049667609 : Int) * (19039387021179357018964986242341994350217371364680807869678769504744326637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-39051579137409231227832464300358596382932963428213271011258779007853616216993053949189374800933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH2) = N3.frac (-39051579137409231227832464300358596382932963428213271011258779007853616216993053949189374800933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-39051579137409231227832464300358596382932963428213271011258779007853616216993053949189374800933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9597921180583884304577831874081800358172237830798091218398245350033801787207381302599721603369947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH2)) = N3.frac (9597921180583884304577831874081800358172237830798091218398245350033801787207381302599721603369947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9597921180583884304577831874081800358172237830798091218398245350033801787207381302599721603369947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9597921180583884304577831874081800358172237830798091218398245350033801787207381302599721603369947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH2)) = q11EdgeS003G008082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P06AtanDown ^ 2) 1 4 q11EdgeS003G008082P06AtanH2 q11EdgeS003G008082P06AtanH1 q11EdgeS003G008082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_193c9fb9146f1335 : q11EdgeS003G008082P06AtanH0 = N3.frac (8718102652211834094541252268576022457048525847217714217308984531208896927658870457835386970042773067354549952499829569437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanH0_exact : hsum (-q11EdgeS003G008082P06AtanDown ^ 2) 0 6 = q11EdgeS003G008082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge8 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (-2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P06AtanH0 = N3.frac (8718102652211834094541252268576022457048525847217714217308984531208896927658870457835386970042773067354549952499829569437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_193c9fb9146f1335
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P06AtanH1 = N3.frac (9597921180583884304577831874081800358172237830798091218398245350033801787207381302599721603369947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_788ea1f3682d2afa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2051094349517049667609 : Int) * (9597921180583884304577831874081800358172237830798091218398245350033801787207381302599721603369947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-19686241900605615573747664031825340365957133400703235775229014116634332388350967351840714640505825150727870630609946723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH1) = N3.frac (-19686241900605615573747664031825340365957133400703235775229014116634332388350967351840714640505825150727870630609946723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-19686241900605615573747664031825340365957133400703235775229014116634332388350967351840714640505825150727870630609946723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8718102652211834094541252268576022457048525847217714217308984531208896927658870457835386970042773067354549952499829569437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH1)) = N3.frac (8718102652211834094541252268576022457048525847217714217308984531208896927658870457835386970042773067354549952499829569437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8718102652211834094541252268576022457048525847217714217308984531208896927658870457835386970042773067354549952499829569437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8718102652211834094541252268576022457048525847217714217308984531208896927658870457835386970042773067354549952499829569437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P06AtanDown ^ 2)) * q11EdgeS003G008082P06AtanH1)) = q11EdgeS003G008082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P06AtanDown ^ 2) 0 5 q11EdgeS003G008082P06AtanH1 q11EdgeS003G008082P06AtanH0 q11EdgeS003G008082P06AtanH1_exact hBridge33
theorem q11EdgeS003G008082P06AtanP0_exact : (q11EdgeS003G008082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fbef28d55d4f58a1 : q11EdgeS003G008082P06AtanP1 = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanP1_exact : (q11EdgeS003G008082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G008082P06AtanP1 = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fbef28d55d4f58a1
  have hBridge2 : q11EdgeS003G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge10 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2051094349517049667609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P06AtanP0 * (q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2051094349517049667609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2051094349517049667609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P06AtanP0 * (q11EdgeS003G008082P06AtanDown ^ 2)) = q11EdgeS003G008082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06AtanDown ^ 2) 0 q11EdgeS003G008082P06AtanP0 q11EdgeS003G008082P06AtanP1 q11EdgeS003G008082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2fec3d89f12b7b2b : q11EdgeS003G008082P06AtanP2 = N3.frac (4206988030620769104037636841856577383776881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanP2_exact : (q11EdgeS003G008082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G008082P06AtanP2 = N3.frac (4206988030620769104037636841856577383776881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fec3d89f12b7b2b
  have hBridge2 : q11EdgeS003G008082P06AtanP1 = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fbef28d55d4f58a1
  have hBridge3 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge10 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2051094349517049667609 : Int) * (2051094349517049667609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4206988030620769104037636841856577383776881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P06AtanP1 * (q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (4206988030620769104037636841856577383776881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4206988030620769104037636841856577383776881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4206988030620769104037636841856577383776881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P06AtanP1 * (q11EdgeS003G008082P06AtanDown ^ 2)) = q11EdgeS003G008082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06AtanDown ^ 2) 1 q11EdgeS003G008082P06AtanP1 q11EdgeS003G008082P06AtanP2 q11EdgeS003G008082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_70eed94bd57527c4 : q11EdgeS003G008082P06AtanP3 = N3.frac (8628929378092120234192900188820829409253760730677692150068747529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanP3_exact : (q11EdgeS003G008082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G008082P06AtanP3 = N3.frac (8628929378092120234192900188820829409253760730677692150068747529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70eed94bd57527c4
  have hBridge2 : q11EdgeS003G008082P06AtanP2 = N3.frac (4206988030620769104037636841856577383776881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fec3d89f12b7b2b
  have hBridge3 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge10 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4206988030620769104037636841856577383776881 : Int) * (2051094349517049667609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8628929378092120234192900188820829409253760730677692150068747529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P06AtanP2 * (q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (8628929378092120234192900188820829409253760730677692150068747529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8628929378092120234192900188820829409253760730677692150068747529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8628929378092120234192900188820829409253760730677692150068747529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P06AtanP2 * (q11EdgeS003G008082P06AtanDown ^ 2)) = q11EdgeS003G008082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06AtanDown ^ 2) 2 q11EdgeS003G008082P06AtanP2 q11EdgeS003G008082P06AtanP3 q11EdgeS003G008082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8c8aac81acab0d4f : q11EdgeS003G008082P06AtanP4 = N3.frac (17698748289786417280545680006882938453830920125401474123897785713743888077368390088161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanP4_exact : (q11EdgeS003G008082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G008082P06AtanP4 = N3.frac (17698748289786417280545680006882938453830920125401474123897785713743888077368390088161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8c8aac81acab0d4f
  have hBridge2 : q11EdgeS003G008082P06AtanP3 = N3.frac (8628929378092120234192900188820829409253760730677692150068747529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70eed94bd57527c4
  have hBridge3 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge10 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8628929378092120234192900188820829409253760730677692150068747529 : Int) * (2051094349517049667609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (17698748289786417280545680006882938453830920125401474123897785713743888077368390088161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P06AtanP3 * (q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (17698748289786417280545680006882938453830920125401474123897785713743888077368390088161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17698748289786417280545680006882938453830920125401474123897785713743888077368390088161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (17698748289786417280545680006882938453830920125401474123897785713743888077368390088161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P06AtanP3 * (q11EdgeS003G008082P06AtanDown ^ 2)) = q11EdgeS003G008082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06AtanDown ^ 2) 3 q11EdgeS003G008082P06AtanP3 q11EdgeS003G008082P06AtanP4 q11EdgeS003G008082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e274032a1afd6443 : q11EdgeS003G008082P06AtanP5 = N3.frac (36301802610705466821412616162988993716867097830407816575321934924512985055561165854413263072716095256077049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanP5_exact : (q11EdgeS003G008082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G008082P06AtanP5 = N3.frac (36301802610705466821412616162988993716867097830407816575321934924512985055561165854413263072716095256077049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e274032a1afd6443
  have hBridge2 : q11EdgeS003G008082P06AtanP4 = N3.frac (17698748289786417280545680006882938453830920125401474123897785713743888077368390088161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8c8aac81acab0d4f
  have hBridge3 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge10 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17698748289786417280545680006882938453830920125401474123897785713743888077368390088161 : Int) * (2051094349517049667609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (36301802610705466821412616162988993716867097830407816575321934924512985055561165854413263072716095256077049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P06AtanP4 * (q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (36301802610705466821412616162988993716867097830407816575321934924512985055561165854413263072716095256077049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36301802610705466821412616162988993716867097830407816575321934924512985055561165854413263072716095256077049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (36301802610705466821412616162988993716867097830407816575321934924512985055561165854413263072716095256077049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P06AtanP4 * (q11EdgeS003G008082P06AtanDown ^ 2)) = q11EdgeS003G008082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06AtanDown ^ 2) 4 q11EdgeS003G008082P06AtanP4 q11EdgeS003G008082P06AtanP5 q11EdgeS003G008082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0502e7a3b84f88e : q11EdgeS003G008082P06AtanP6 = N3.frac (74458422212101264874279199254223358912775170513211155333112200192599972389469125737021085801091257218554274161475120922743605841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanP6_exact : (q11EdgeS003G008082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G008082P06AtanP6 = N3.frac (74458422212101264874279199254223358912775170513211155333112200192599972389469125737021085801091257218554274161475120922743605841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d0502e7a3b84f88e
  have hBridge2 : q11EdgeS003G008082P06AtanP5 = N3.frac (36301802610705466821412616162988993716867097830407816575321934924512985055561165854413263072716095256077049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e274032a1afd6443
  have hBridge3 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45289009147 : Int) * (-45289009147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051094349517049667609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P06AtanDown ^ 2) = (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanDown) := pow_two q11EdgeS003G008082P06AtanDown
  have hBridge10 : (q11EdgeS003G008082P06AtanDown ^ 2) = N3.frac (2051094349517049667609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36301802610705466821412616162988993716867097830407816575321934924512985055561165854413263072716095256077049 : Int) * (2051094349517049667609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (74458422212101264874279199254223358912775170513211155333112200192599972389469125737021085801091257218554274161475120922743605841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P06AtanP5 * (q11EdgeS003G008082P06AtanDown ^ 2)) = N3.frac (74458422212101264874279199254223358912775170513211155333112200192599972389469125737021085801091257218554274161475120922743605841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74458422212101264874279199254223358912775170513211155333112200192599972389469125737021085801091257218554274161475120922743605841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (74458422212101264874279199254223358912775170513211155333112200192599972389469125737021085801091257218554274161475120922743605841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P06AtanP5 * (q11EdgeS003G008082P06AtanDown ^ 2)) = q11EdgeS003G008082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P06AtanDown ^ 2) 5 q11EdgeS003G008082P06AtanP5 q11EdgeS003G008082P06AtanP6 q11EdgeS003G008082P06AtanP5_exact hBridge19
def q11EdgeS003G008082P06AtanSeries : QI := ⟨((-1551307212110697615639812397738819040250656512091687844733872641784891751177686711912821028117383400466454579150923851349052273753857002489692219894796829763 : Rat) / (45045 * 2 ^ 507)), ((-1551307212093508821427325438070658269251292396701453274721353518592330774750089350868127245375850282337570290072108354017851482396762971561257826755361192893 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G008082P06AtanShifted : QI := ⟨((292999107293825373896377186740505338294253519330993087856138715068306230497828472458389724103527838376543161652096438066659346261189055954392215094032259169514101716970797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((292999107295464625057021158081726889130459823179545407019297930545233749238369904373837122435880433787082008222480798154766396601159136562615043207363066397383356685849299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G008082P06AtanPositive : QI := ⟨((2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G008082P06AtanValue : QI := ⟨((1548125883495 : Rat) / 1099511627776), ((1548125883497 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f551e894785de36d : q11EdgeS003G008082P06AtanSeries.lo = N3.frac (-1551307212110697615639812397738819040250656512091687844733872641784891751177686711912821028117383400466454579150923851349052273753857002489692219894796829763) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fec5dc32c96fd25 : q11EdgeS003G008082P06AtanSeries.hi = N3.frac (-1551307212093508821427325438070658269251292396701453274721353518592330774750089350868127245375850282337570290072108354017851482396762971561257826755361192893) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanSeries_exact : atser q11EdgeS003G008082P06AtanRatio = q11EdgeS003G008082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082P06AtanRatio q11EdgeS003G008082P06AtanDown q11EdgeS003G008082P06AtanUp q11EdgeS003G008082P06AtanH0 q11EdgeS003G008082P06AtanP6 q11EdgeS003G008082P06AtanSeries
    q11EdgeS003G008082P06AtanDown_exact q11EdgeS003G008082P06AtanUp_exact q11EdgeS003G008082P06AtanH0_exact q11EdgeS003G008082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P06AtanDown = N3.frac (-45289009147) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G008082P06AtanUp = N3.frac (-90578018293) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082P06AtanH0 = N3.frac (8718102652211834094541252268576022457048525847217714217308984531208896927658870457835386970042773067354549952499829569437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_193c9fb9146f1335
  have hBridge7 : q11EdgeS003G008082P06AtanP6 = N3.frac (74458422212101264874279199254223358912775170513211155333112200192599972389469125737021085801091257218554274161475120922743605841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d0502e7a3b84f88e
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-45289009147 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45289009146 rfl
  have hBridge11 : q11EdgeS003G008082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-45289009147 : Int) * (8718102652211834094541252268576022457048525847217714217308984531208896927658870457835386970042773067354549952499829569437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-394834230760506714089325236760373981722148101717508983688138546159201239924522781460594918306551764428665459890833196886173364640239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanH0) = N3.frac (-394834230760506714089325236760373981722148101717508983688138546159201239924522781460594918306551764428665459890833196886173364640239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G008082P06AtanDown) = N3.frac (45289009147) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45289009147) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45289009147 : Int) * (74458422212101264874279199254223358912775170513211155333112200192599972389469125737021085801091257218554274161475120922743605841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3372148164635042158981500460056357280181738672527304698223756266499955311258614681978041071377493770752834300614992506483066245268811627627 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G008082P06AtanDown) * q11EdgeS003G008082P06AtanP6) = N3.frac (3372148164635042158981500460056357280181738672527304698223756266499955311258614681978041071377493770752834300614992506483066245268811627627) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3372148164635042158981500460056357280181738672527304698223756266499955311258614681978041071377493770752834300614992506483066245268811627627 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3372148164635042158981500460056357280181738672527304698223756266499955311258614681978041071377493770752834300614992506483066245268811627627 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G008082P06AtanDown) * q11EdgeS003G008082P06AtanP6) / (13 : Rat)) = N3.frac (3372148164635042158981500460056357280181738672527304698223756266499955311258614681978041071377493770752834300614992506483066245268811627627) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-394834230760506714089325236760373981722148101717508983688138546159201239924522781460594918306551764428665459890833196886173364640239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3372148164635042158981500460056357280181738672527304698223756266499955311258614681978041071377493770752834300614992506483066245268811627627 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1551307212110697615639812397738819040250656512091687844733872641784891751177686711912821028117383400466454579150923851349052273753857002489692219894796829763 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanH0) - (((-q11EdgeS003G008082P06AtanDown) * q11EdgeS003G008082P06AtanP6) / (13 : Rat))) = N3.frac (-1551307212110697615639812397738819040250656512091687844733872641784891751177686711912821028117383400466454579150923851349052273753857002489692219894796829763) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-394834230760506714089325236760373981722148101717508983688138546159201239924522781460594918306551764428665459890833196886173364640239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3372148164635042158981500460056357280181738672527304698223756266499955311258614681978041071377493770752834300614992506483066245268811627627 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1551307212110674246653031476896657298452468321535736185284872027563333060546759867222514005917637292641829933119092534207349011855787074840612507030217374653 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanH0) + (((-q11EdgeS003G008082P06AtanDown) * q11EdgeS003G008082P06AtanP6) / (13 : Rat))) = N3.frac (-1551307212110674246653031476896657298452468321535736185284872027563333060546759867222514005917637292641829933119092534207349011855787074840612507030217374653) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-90578018293 : Int) * 549755813888 - (-45289009147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G008082P06AtanUp - q11EdgeS003G008082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1551307212110674246653031476896657298452468321535736185284872027563333060546759867222514005917637292641829933119092534207349011855787074840612507030217374653 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1551307212093508821427325438070658269251292396701453274721353518592330774750089350868127245375850282337570290072108354017851482396762971561257826755361192893 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanH0) + (((-q11EdgeS003G008082P06AtanDown) * q11EdgeS003G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P06AtanUp - q11EdgeS003G008082P06AtanDown)) = N3.frac (-1551307212093508821427325438070658269251292396701453274721353518592330774750089350868127245375850282337570290072108354017851482396762971561257826755361192893) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G008082P06AtanSeries.lo = N3.frac (-1551307212110697615639812397738819040250656512091687844733872641784891751177686711912821028117383400466454579150923851349052273753857002489692219894796829763) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f551e894785de36d
  have hBridge53 : q11EdgeS003G008082P06AtanSeries.hi = N3.frac (-1551307212093508821427325438070658269251292396701453274721353518592330774750089350868127245375850282337570290072108354017851482396762971561257826755361192893) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fec5dc32c96fd25
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1551307212110697615639812397738819040250656512091687844733872641784891751177686711912821028117383400466454579150923851349052273753857002489692219894796829763 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1551307212110697615639812397738819040250656512091687844733872641784891751177686711912821028117383400466454579150923851349052273753857002489692219894796829763 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanH0) - (((-q11EdgeS003G008082P06AtanDown) * q11EdgeS003G008082P06AtanP6) / (13 : Rat))) = q11EdgeS003G008082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1551307212093508821427325438070658269251292396701453274721353518592330774750089350868127245375850282337570290072108354017851482396762971561257826755361192893 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1551307212093508821427325438070658269251292396701453274721353518592330774750089350868127245375850282337570290072108354017851482396762971561257826755361192893 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G008082P06AtanDown * q11EdgeS003G008082P06AtanH0) + (((-q11EdgeS003G008082P06AtanDown) * q11EdgeS003G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P06AtanUp - q11EdgeS003G008082P06AtanDown)) = q11EdgeS003G008082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9c2d1e05e24231af : q11EdgeS003G008082P06AtanShifted.lo = N3.frac (292999107293825373896377186740505338294253519330993087856138715068306230497828472458389724103527838376543161652096438066659346261189055954392215094032259169514101716970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_642ce5277eef0917 : q11EdgeS003G008082P06AtanShifted.hi = N3.frac (292999107295464625057021158081726889130459823179545407019297930545233749238369904373837122435880433787082008222480798154766396601159136562615043207363066397383356685849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanShifted_exact : atanS q11EdgeS003G008082P06AtanReduced = q11EdgeS003G008082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082P06AtanReduced q11EdgeS003G008082P06AtanRatio q11EdgeS003G008082P06AtanIndex q11EdgeS003G008082P06AtanSeries q11EdgeS003G008082P06AtanShifted
    q11EdgeS003G008082P06AtanIndex_exact q11EdgeS003G008082P06AtanRatio_exact q11EdgeS003G008082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G008082P06AtanSeries.lo = N3.frac (-1551307212110697615639812397738819040250656512091687844733872641784891751177686711912821028117383400466454579150923851349052273753857002489692219894796829763) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f551e894785de36d
  have hBridge9 : q11EdgeS003G008082P06AtanSeries.hi = N3.frac (-1551307212093508821427325438070658269251292396701453274721353518592330774750089350868127245375850282337570290072108354017851482396762971561257826755361192893) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fec5dc32c96fd25
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1551307212110697615639812397738819040250656512091687844733872641784891751177686711912821028117383400466454579150923851349052273753857002489692219894796829763 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (292999107293825373896377186740505338294253519330993087856138715068306230497828472458389724103527838376543161652096438066659346261189055954392215094032259169514101716970797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G008082P06AtanSeries.lo) = N3.frac (292999107293825373896377186740505338294253519330993087856138715068306230497828472458389724103527838376543161652096438066659346261189055954392215094032259169514101716970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1551307212093508821427325438070658269251292396701453274721353518592330774750089350868127245375850282337570290072108354017851482396762971561257826755361192893 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (292999107295464625057021158081726889130459823179545407019297930545233749238369904373837122435880433787082008222480798154766396601159136562615043207363066397383356685849299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G008082P06AtanSeries.hi) = N3.frac (292999107295464625057021158081726889130459823179545407019297930545233749238369904373837122435880433787082008222480798154766396601159136562615043207363066397383356685849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G008082P06AtanShifted.lo = N3.frac (292999107293825373896377186740505338294253519330993087856138715068306230497828472458389724103527838376543161652096438066659346261189055954392215094032259169514101716970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c2d1e05e24231af
  have hBridge21 : q11EdgeS003G008082P06AtanShifted.hi = N3.frac (292999107295464625057021158081726889130459823179545407019297930545233749238369904373837122435880433787082008222480798154766396601159136562615043207363066397383356685849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_642ce5277eef0917
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (292999107293825373896377186740505338294253519330993087856138715068306230497828472458389724103527838376543161652096438066659346261189055954392215094032259169514101716970797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (292999107293825373896377186740505338294253519330993087856138715068306230497828472458389724103527838376543161652096438066659346261189055954392215094032259169514101716970797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G008082P06AtanSeries.lo) = q11EdgeS003G008082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (292999107295464625057021158081726889130459823179545407019297930545233749238369904373837122435880433787082008222480798154766396601159136562615043207363066397383356685849299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (292999107295464625057021158081726889130459823179545407019297930545233749238369904373837122435880433787082008222480798154766396601159136562615043207363066397383356685849299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G008082P06AtanSeries.hi) = q11EdgeS003G008082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G008082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2cec442d58af7142 : q11EdgeS003G008082P06AtanPositive.lo = N3.frac (2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_582cedafe4c1e162 : q11EdgeS003G008082P06AtanPositive.hi = N3.frac (2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P06AtanPositive_exact : atanP q11EdgeS003G008082P06AtanMagnitude = q11EdgeS003G008082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082P06AtanMagnitude q11EdgeS003G008082P06AtanReduced q11EdgeS003G008082P06AtanShifted q11EdgeS003G008082P06AtanPositive
    q11EdgeS003G008082P06AtanReduced_exact q11EdgeS003G008082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P06AtanMagnitude = N3.frac (27897773629867689) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (1 : Int) * 4581854900000000 < (27897773629867689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23315918729867688 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082P06AtanShifted.lo = N3.frac (292999107293825373896377186740505338294253519330993087856138715068306230497828472458389724103527838376543161652096438066659346261189055954392215094032259169514101716970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c2d1e05e24231af
  have hBridge24 : q11EdgeS003G008082P06AtanShifted.hi = N3.frac (292999107295464625057021158081726889130459823179545407019297930545233749238369904373837122435880433787082008222480798154766396601159136562615043207363066397383356685849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_642ce5277eef0917
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (292999107295464625057021158081726889130459823179545407019297930545233749238369904373837122435880433787082008222480798154766396601159136562615043207363066397383356685849299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P06AtanShifted.hi) = N3.frac (2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (292999107293825373896377186740505338294253519330993087856138715068306230497828472458389724103527838376543161652096438066659346261189055954392215094032259169514101716970797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P06AtanShifted.lo) = N3.frac (2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082P06AtanPositive.lo = N3.frac (2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cec442d58af7142
  have hBridge46 : q11EdgeS003G008082P06AtanPositive.hi = N3.frac (2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_582cedafe4c1e162
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P06AtanShifted.hi) = q11EdgeS003G008082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P06AtanShifted.lo) = q11EdgeS003G008082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082P06AtanValue_exact : atanI q11EdgeS003G008082P06AtanArgument = q11EdgeS003G008082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082P06AtanArgument q11EdgeS003G008082P06AtanMagnitude q11EdgeS003G008082P06AtanPositive q11EdgeS003G008082P06AtanValue
    q11EdgeS003G008082P06AtanMagnitude_exact q11EdgeS003G008082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P06AtanArgument = N3.frac (27897773629867689) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (0 : Int) * 4581854900000000 ≤ (27897773629867689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27897773629867689 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P06AtanPositive.lo = N3.frac (2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cec442d58af7142
  have hBridge10 : q11EdgeS003G008082P06AtanPositive.hi = N3.frac (2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_582cedafe4c1e162
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1548125883495 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 149294245055824607877923120414324204771048735028373127107880774778311060172473599888671483362861130360017955249540574771461262494735155413252067466589351962030907857043456 rfl
  have hInt13 : (2534316930114264004090069738874498508443933830864879221629112998003669711965817309079361845789203471423693971513585253408982286926640191490009928957995203151381892304891181 : Int) * 1099511627776 < ((1548125883495 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1650631047091168928923152683950900451132254987676825279169888508374647275509271582297814128317074816403430417388715570231104549530526166975507497050786648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G008082P06AtanPositive.lo) = N3.frac (1548125883495) 1099511627776 := root129_rdn_cert (1548125883495 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1548125883497 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151744674777375208083114671780937737769842275609096679560385942524363342022584323688173234874381729916439350784468122703509143163516820817414922289000742237953751030693887 rfl
  have hInt17 : (2534316930115903255259713336676455026964145513735257664071788732094123222737747587410574035799964792745165246142369293230906579129801552823245586131452316991194945096356563 : Int) * 1099511627776 ≤ (1548125883497 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1648180617369618328717961132584286918133461447096101726717383340628594993659160858498312376805554216847009021853788022299056668861744501571344642228375257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G008082P06AtanPositive.hi) = N3.frac (1548125883497) 1099511627776 := root129_rup_cert (1548125883497 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082P06AtanValue.lo = N3.frac (1548125883495) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082P06AtanValue.hi = N3.frac (1548125883497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1548125883495 : Int) * 1099511627776 = (1548125883495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082P06AtanPositive.lo) = q11EdgeS003G008082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1548125883497 : Int) * 1099511627776 = (1548125883497 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082P06AtanPositive.hi) = q11EdgeS003G008082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082P06 : EV := ⟨⟨((-328441739481 : Rat) / 549755813888), ((-41055217435 : Rat) / 68719476736)⟩, ⟨((184808396453 : Rat) / 549755813888), ((369616792907 : Rat) / 1099511627776)⟩, ⟨((1548125883495 : Rat) / 1099511627776), ((1548125883497 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G008082P06AtU_exact : edge q11EdgeS003G008082P06U q11EdgeS003G008082Y = q11EdgeS003G008082P06 := by
  refine q11Edge082_exact q11EdgeS003G008082P06U q11EdgeS003G008082Y q11EdgeS003G008082P06LogArgument q11EdgeS003G008082P06AtanArgument q11EdgeS003G008082P06LogValue q11EdgeS003G008082P06AtanValue q11EdgeS003G008082P06
    q11EdgeS003G008082P06LogArgument_exact q11EdgeS003G008082P06AtanArgument_exact q11EdgeS003G008082P06LogValue_exact q11EdgeS003G008082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P06U = N3.frac (27897773629867689) (20200162032805000) := rfl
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
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (27897773629867689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27897773629867689 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082P06LogValue.lo = N3.frac (184808396453) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G008082P06LogValue.hi = N3.frac (369616792907) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (184808396453 : Int) * (549755813888 : Int) = (184808396453 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.lo) = N3.frac (184808396453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (369616792907 : Int) * (1099511627776 : Int) = (369616792907 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.hi) = N3.frac (369616792907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082P06AtanValue.lo = N3.frac (1548125883495) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082P06AtanValue.hi = N3.frac (1548125883497) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((184808396453 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-364947417435 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.lo) - (1 : Rat)) = N3.frac (-364947417435) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2221031303802837866119168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27897773629867689 : Int) * (-364947417435 : Int) * (2221031303802837866119168000 : Int) = (-2036244087681291736260351543 : Int) * 20200162032805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2036244087681291736260351543) (2221031303802837866119168000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1548125883495 : Int) * (138814456487677366632448 : Int) = (44333051031927467971875 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082P06AtanValue.lo) = N3.frac (44333051031927467971875) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2221031303802837866119168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2221031303802837866119168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2036244087681291736260351543 : Int) * 138814456487677366632448 + (44333051031927467971875 : Int) * 2221031303802837866119168000) * (2221031303802837866119168000 : Int) = (-1326915271170452248710351543 : Int) * 2221031303802837866119168000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P06AtanValue.lo)) = N3.frac (-1326915271170452248710351543) (2221031303802837866119168000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((369616792907 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-729894834869 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.hi) - (1 : Rat)) = N3.frac (-729894834869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27897773629867689 : Int) * (-729894834869 : Int) * (22210313038028378661191680000 : Int) = (-20362440876785019588973647741 : Int) * 20200162032805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.hi) - (1 : Rat))) = N3.frac (-20362440876785019588973647741) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (1548125883497 : Int) * (138814456487677366632448 : Int) = (44333051031984741158125 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082P06AtanValue.hi) = N3.frac (44333051031984741158125) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20362440876785019588973647741 : Int) * 138814456487677366632448 + (44333051031984741158125 : Int) * 22210313038028378661191680000) * (22210313038028378661191680000 : Int) = (-13269152711667461003673647741 : Int) * 22210313038028378661191680000 * 138814456487677366632448 := rfl
  have hBridge77 : ((q11EdgeS003G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P06AtanValue.hi)) = N3.frac (-13269152711667461003673647741) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2221031303802837866119168000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-656883478962 : Int) * 2221031303802837866119168000 ≤ (-1326915271170452248710351543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58481291189243727820357632 rfl
  have hInt80 : (-1326915271170452248710351543 : Int) * 1099511627776 < ((-656883478962 : Int)+1) * 2221031303802837866119168000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2162550012613594138298810367 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P06AtanValue.lo))) = N3.frac (-656883478962) 1099511627776 := root129_rdn_cert (-656883478962 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22210313038028378661191680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-656883478960 : Int)-1) * 22210313038028378661191680000 < (-13269152711667461003673647741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19124031847631132885709225983 rfl
  have hInt84 : (-13269152711667461003673647741 : Int) * 1099511627776 ≤ (-656883478960 : Int) * 22210313038028378661191680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3086281190397245775482454016 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P06AtanValue.hi))) = N3.frac (-656883478960) 1099511627776 := root129_rup_cert (-656883478960 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082P06.g.lo = N3.frac (-328441739481) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-656883478962 : Int) * 549755813888 = (-328441739481 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P06AtanValue.lo))) = q11EdgeS003G008082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082P06.g.hi = N3.frac (-41055217435) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-656883478960 : Int) * 68719476736 = (-41055217435 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P06AtanValue.hi))) = q11EdgeS003G008082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082P06.l.lo = N3.frac (184808396453) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (184808396453 : Int) * 549755813888 = (184808396453 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.lo) = q11EdgeS003G008082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082P06.l.hi = N3.frac (369616792907) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (369616792907 : Int) * 1099511627776 = (369616792907 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P06LogValue.hi) = q11EdgeS003G008082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082P06.a.lo = N3.frac (1548125883495) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1548125883495 : Int) * 1099511627776 = (1548125883495 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082P06AtanValue.lo = q11EdgeS003G008082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082P06.a.hi = N3.frac (1548125883497) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1548125883497 : Int) * 1099511627776 = (1548125883497 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G008082P06AtanValue.hi = q11EdgeS003G008082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082P06_exact : edge (q11EdgeS003G008082X - pinnedEdge 6) q11EdgeS003G008082Y = q11EdgeS003G008082P06 := by
  rw [q11EdgeS003G008082P06U_exact]
  exact q11EdgeS003G008082P06AtU_exact

end Li2Lean.P0.Q11Data
end
