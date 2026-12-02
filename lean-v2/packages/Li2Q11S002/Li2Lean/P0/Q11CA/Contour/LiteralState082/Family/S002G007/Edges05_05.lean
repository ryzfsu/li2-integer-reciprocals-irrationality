/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082P05U : Rat := ((954230390518860421237 : Rat) / 627823458331193502500)
def q11EdgeS002G007082P05LogArgument : Rat := ((919809699336409268531965971586237080610169 : Rat) / 394162294830939864123052426098217506250000)
def q11EdgeS002G007082P05AtanArgument : Rat := ((954230390518860421237 : Rat) / 96198030887500000000)
theorem q11EdgeS002G007082P05U_exact : q11EdgeS002G007082X - pinnedEdge 5 = q11EdgeS002G007082P05U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 32 - (28 : Int) * 1255646916662387005000) * (627823458331193502500 : Int) = (954230390518860421237 : Int) * 1255646916662387005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G007082X - pinnedEdge 5) = N3.frac (954230390518860421237) (627823458331193502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082P05U = N3.frac (954230390518860421237) (627823458331193502500) := rfl
  have hInt9 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (954230390518860421237 : Int) * 627823458331193502500 = (954230390518860421237 : Int) * 627823458331193502500 := rfl
  have hBridge12 : (q11EdgeS002G007082X - pinnedEdge 5) = q11EdgeS002G007082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082P05LogArgument_exact : q11EdgeS002G007082P05U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082P05LogArgument := by
  have hBridge1 : q11EdgeS002G007082P05U = N3.frac (954230390518860421237) (627823458331193502500) := rfl
  have hInt2 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954230390518860421237 : Int) * (954230390518860421237 : Int) * (394162294830939864123052426098217506250000 : Int) = (910555638189776864494309721586237080610169 : Int) * 627823458331193502500 * 627823458331193502500 := rfl
  have hBridge6 : (q11EdgeS002G007082P05U * q11EdgeS002G007082P05U) = N3.frac (910555638189776864494309721586237080610169) (394162294830939864123052426098217506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05U ^ 2) = (q11EdgeS002G007082P05U * q11EdgeS002G007082P05U) := pow_two q11EdgeS002G007082P05U
  have hBridge8 : (q11EdgeS002G007082P05U ^ 2) = N3.frac (910555638189776864494309721586237080610169) (394162294830939864123052426098217506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((910555638189776864494309721586237080610169 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 394162294830939864123052426098217506250000) * (394162294830939864123052426098217506250000 : Int) = (919809699336409268531965971586237080610169 : Int) * 394162294830939864123052426098217506250000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082P05U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (919809699336409268531965971586237080610169) (394162294830939864123052426098217506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082P05LogArgument = N3.frac (919809699336409268531965971586237080610169) (394162294830939864123052426098217506250000) := rfl
  have hInt23 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (919809699336409268531965971586237080610169 : Int) * 394162294830939864123052426098217506250000 = (919809699336409268531965971586237080610169 : Int) * 394162294830939864123052426098217506250000 := rfl
  have hBridge26 : ((q11EdgeS002G007082P05U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082P05AtanArgument_exact : q11EdgeS002G007082P05U / q11EdgeS002G007082Y = q11EdgeS002G007082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G007082P05U = N3.frac (954230390518860421237) (627823458331193502500) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (954230390518860421237 : Int) * 251129383332477401 * (96198030887500000000 : Int) = (954230390518860421237 : Int) * 627823458331193502500 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082P05U / q11EdgeS002G007082Y) = N3.frac (954230390518860421237) (96198030887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082P05AtanArgument = N3.frac (954230390518860421237) (96198030887500000000) := rfl
  have hInt10 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (954230390518860421237 : Int) * 96198030887500000000 = (954230390518860421237 : Int) * 96198030887500000000 := rfl
  have hBridge13 : (q11EdgeS002G007082P05U / q11EdgeS002G007082Y) = q11EdgeS002G007082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082P05LogK : Int := 1
def q11EdgeS002G007082P05LogDown : Rat := ((1282899801711 : Rat) / 1099511627776)
def q11EdgeS002G007082P05LogUp : Rat := ((80181237607 : Rat) / 68719476736)
def q11EdgeS002G007082P05LogY : Rat := ((183388173935 : Rat) / 2382411429487)
theorem q11EdgeS002G007082P05LogK_exact : logRed q11EdgeS002G007082P05LogArgument = q11EdgeS002G007082P05LogK := by
  have hBridge1 : q11EdgeS002G007082P05LogArgument = N3.frac (919809699336409268531965971586237080610169) (394162294830939864123052426098217506250000) := rfl
  have hInt2 : (394162294830939864123052426098217506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (112464957745936593628463116783914042637929 : Int) * 919809699336409268531965971586237080610169 + (-262446104883119490110505832151546849189546 : Int) * 394162294830939864123052426098217506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082P05LogArgument.num = (919809699336409268531965971586237080610169 : Int) ∧ q11EdgeS002G007082P05LogArgument.den = (394162294830939864123052426098217506250000 : Nat) := N3.canonical hInt2 (112464957745936593628463116783914042637929) (-262446104883119490110505832151546849189546) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 919809699336409268531965971586237080610169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (919809699336409268531965971586237080610169 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 919809699336409268531965971586237080610169 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 394162294830939864123052426098217506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (394162294830939864123052426098217506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 394162294830939864123052426098217506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (788324589661879728246104852196435012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (919809699336409268531965971586237080610169 : Int) * 1 * (788324589661879728246104852196435012500000 : Int) = (919809699336409268531965971586237080610169 : Int) * 394162294830939864123052426098217506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082P05LogArgument / pow2z (1 : Int)) = N3.frac (919809699336409268531965971586237080610169) (788324589661879728246104852196435012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (788324589661879728246104852196435012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788324589661879728246104852196435012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (919809699336409268531965971586237080610169 : Int) * 3 ≤ (4 : Int) * 788324589661879728246104852196435012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393869260638291107388521494027028808169493 rfl
  have hBridge42 : (q11EdgeS002G007082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (788324589661879728246104852196435012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788324589661879728246104852196435012499999 rfl
  have hInt45 : (2 : Int) * 788324589661879728246104852196435012500000 ≤ (919809699336409268531965971586237080610169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1182779918685468349103688210365841216830507 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G007082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G007082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 919809699336409268531965971586237080610169 : Int) - (Nat.log2 394162294830939864123052426098217506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G007082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G007082P05LogDown_exact : rdn (q11EdgeS002G007082P05LogArgument / pow2z q11EdgeS002G007082P05LogK) = q11EdgeS002G007082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P05LogArgument = N3.frac (919809699336409268531965971586237080610169) (394162294830939864123052426098217506250000) := rfl
  have hInt10 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788324589661879728246104852196435012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919809699336409268531965971586237080610169 : Int) * 1 * (788324589661879728246104852196435012500000 : Int) = (919809699336409268531965971586237080610169 : Int) * 394162294830939864123052426098217506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P05LogArgument / pow2z q11EdgeS002G007082P05LogK) = N3.frac (919809699336409268531965971586237080610169) (788324589661879728246104852196435012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788324589661879728246104852196435012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1282899801711 : Int) * 788324589661879728246104852196435012500000 ≤ (919809699336409268531965971586237080610169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397557964056918617303456902989238100954144 rfl
  have hInt18 : (919809699336409268531965971586237080610169 : Int) * 1099511627776 < ((1282899801711 : Int)+1) * 788324589661879728246104852196435012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390766625604961110942647949207196911545855 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082P05LogArgument / pow2z q11EdgeS002G007082P05LogK)) = N3.frac (1282899801711) 1099511627776 := root129_rdn_cert (1282899801711 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P05LogDown = N3.frac (1282899801711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282899801711 : Int) * 1099511627776 = (1282899801711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082P05LogArgument / pow2z q11EdgeS002G007082P05LogK)) = q11EdgeS002G007082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P05LogUp_exact : rup (q11EdgeS002G007082P05LogArgument / pow2z q11EdgeS002G007082P05LogK) = q11EdgeS002G007082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P05LogArgument = N3.frac (919809699336409268531965971586237080610169) (394162294830939864123052426098217506250000) := rfl
  have hInt10 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788324589661879728246104852196435012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919809699336409268531965971586237080610169 : Int) * 1 * (788324589661879728246104852196435012500000 : Int) = (919809699336409268531965971586237080610169 : Int) * 394162294830939864123052426098217506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P05LogArgument / pow2z q11EdgeS002G007082P05LogK) = N3.frac (919809699336409268531965971586237080610169) (788324589661879728246104852196435012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788324589661879728246104852196435012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1282899801712 : Int)-1) * 788324589661879728246104852196435012500000 < (919809699336409268531965971586237080610169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397557964056918617303456902989238100954143 rfl
  have hInt18 : (919809699336409268531965971586237080610169 : Int) * 1099511627776 ≤ (1282899801712 : Int) * 788324589661879728246104852196435012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390766625604961110942647949207196911545856 rfl
  have hBridge19 : (rup (q11EdgeS002G007082P05LogArgument / pow2z q11EdgeS002G007082P05LogK)) = N3.frac (1282899801712) 1099511627776 := root129_rup_cert (1282899801712 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P05LogUp = N3.frac (80181237607) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282899801712 : Int) * 68719476736 = (80181237607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082P05LogArgument / pow2z q11EdgeS002G007082P05LogK)) = q11EdgeS002G007082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P05LogY_exact : logCoordinate q11EdgeS002G007082P05LogDown = q11EdgeS002G007082P05LogY := by
  have hBridge1 : q11EdgeS002G007082P05LogDown = N3.frac (1282899801711) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1282899801711 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (183388173935 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082P05LogDown - (1 : Rat)) = N3.frac (183388173935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1282899801711 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2382411429487 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082P05LogDown + (1 : Rat)) = N3.frac (2382411429487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183388173935 : Int) * 1099511627776 * (2382411429487 : Int) = (183388173935 : Int) * 1099511627776 * (2382411429487 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082P05LogDown - (1 : Rat)) / (q11EdgeS002G007082P05LogDown + (1 : Rat))) = N3.frac (183388173935) (2382411429487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082P05LogDown = ((q11EdgeS002G007082P05LogDown - (1 : Rat)) / (q11EdgeS002G007082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082P05LogDown = N3.frac (183388173935) (2382411429487) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt23 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183388173935 : Int) * 2382411429487 = (183388173935 : Int) * 2382411429487 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082P05LogDown = q11EdgeS002G007082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082P05LogH0 : Rat := ((4090353634464783236888409407021416703838376127670047225494526053490250829804487940265926327190424665213576633688452633411758332 : Rat) / 4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357)
def q11EdgeS002G007082P05LogH1 : Rat := ((240599037431414589386211079550786520949348715354041561224015788955223970968090440978785502018732549191 : Rat) / 719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653)
def q11EdgeS002G007082P05LogH2 : Rat := ((127255481797953355208108765286273061697109685575032820685988070042730197404512 : Rat) / 633583447140183492917298727242409212420815188725554457881223189876741857278185)
def q11EdgeS002G007082P05LogH3 : Rat := ((3204120055359556736011989480348254676868502460657839 : Rat) / 22325453538328474174269673110246567753555090420214773)
def q11EdgeS002G007082P05LogH4 : Rat := ((62737407413906122824372884 : Rat) / 561912537715678786535233731)
def q11EdgeS002G007082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P05LogP1 : Rat := ((33631222339213813384225 : Rat) / 5675884219350290773083169)
def q11EdgeS002G007082P05LogP2 : Rat := ((1131059116029634241848895736567823747478850625 : Rat) / 32215661671469659703130841428927226195606191082561)
def q11EdgeS002G007082P05LogP3 : Rat := ((38038900609987263677824744000780307723340156551235886738744506390625 : Rat) / 182852365697022653078585491267650566355213618679813696358217370815798515809)
def q11EdgeS002G007082P05LogP4 : Rat := ((1279294723953737614778762623047102047137742808336745816039599149687795521510881671062890625 : Rat) / 1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721)
def q11EdgeS002G007082P05LogP5 : Rat := ((43024245298671309207041833882753461228003125816048807587533886597936629599508098600069977456667151772342275390625 : Rat) / 5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849)
def q11EdgeS002G007082P05LogP6 : Rat := ((1446957959616489420713277158302654327784410886713019935121790205240085566908717591726849185760866665875330436481113659828181465087890625 : Rat) / 33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481)
theorem q11EdgeS002G007082P05LogH6_exact : hsum (q11EdgeS002G007082P05LogY ^ 2) 6 0 = q11EdgeS002G007082P05LogH6 := by
  have hBridge1 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt2 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge6 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge8 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082P05LogH5_exact : hsum (q11EdgeS002G007082P05LogY ^ 2) 5 1 = q11EdgeS002G007082P05LogH5 := by
  have hBridge1 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt2 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge6 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge8 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33631222339213813384225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5675884219350290773083169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH6)) = q11EdgeS002G007082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 5 0 q11EdgeS002G007082P05LogH6 q11EdgeS002G007082P05LogH5 q11EdgeS002G007082P05LogH6_exact hBridge32
theorem q11EdgeS002G007082P05LogH4_exact : hsum (q11EdgeS002G007082P05LogY ^ 2) 4 2 = q11EdgeS002G007082P05LogH4 := by
  have hBridge1 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt2 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge6 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge8 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P05LogH4 = N3.frac (62737407413906122824372884) (561912537715678786535233731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62434726412853198503914859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33631222339213813384225 : Int) * (1 : Int) * (62434726412853198503914859 : Int) = (33631222339213813384225 : Int) * 5675884219350290773083169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH5) = N3.frac (33631222339213813384225) (62434726412853198503914859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62434726412853198503914859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (561912537715678786535233731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62434726412853198503914859 + (33631222339213813384225 : Int) * 9) * (561912537715678786535233731 : Int) = (62737407413906122824372884 : Int) * 9 * 62434726412853198503914859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH5)) = N3.frac (62737407413906122824372884) (561912537715678786535233731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (561912537715678786535233731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (561912537715678786535233731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62737407413906122824372884 : Int) * 561912537715678786535233731 = (62737407413906122824372884 : Int) * 561912537715678786535233731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH5)) = q11EdgeS002G007082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 4 1 q11EdgeS002G007082P05LogH5 q11EdgeS002G007082P05LogH4 q11EdgeS002G007082P05LogH5_exact hBridge32
theorem q11EdgeS002G007082P05LogH3_exact : hsum (q11EdgeS002G007082P05LogY ^ 2) 3 3 = q11EdgeS002G007082P05LogH3 := by
  have hBridge1 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt2 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge6 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge8 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P05LogH3 = N3.frac (3204120055359556736011989480348254676868502460657839) (22325453538328474174269673110246567753555090420214773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P05LogH4 = N3.frac (62737407413906122824372884) (561912537715678786535233731) := rfl
  have hInt19 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (561912537715678786535233731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3189350505475496310609953301463795393365012917173539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33631222339213813384225 : Int) * (62737407413906122824372884 : Int) * (3189350505475496310609953301463795393365012917173539 : Int) = (2109935697722917914576596983494183357641363354900 : Int) * 5675884219350290773083169 * 561912537715678786535233731 := rfl
  have hBridge23 : ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH4) = N3.frac (2109935697722917914576596983494183357641363354900) (3189350505475496310609953301463795393365012917173539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3189350505475496310609953301463795393365012917173539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22325453538328474174269673110246567753555090420214773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3189350505475496310609953301463795393365012917173539 + (2109935697722917914576596983494183357641363354900 : Int) * 7) * (22325453538328474174269673110246567753555090420214773 : Int) = (3204120055359556736011989480348254676868502460657839 : Int) * 7 * 3189350505475496310609953301463795393365012917173539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH4)) = N3.frac (3204120055359556736011989480348254676868502460657839) (22325453538328474174269673110246567753555090420214773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22325453538328474174269673110246567753555090420214773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22325453538328474174269673110246567753555090420214773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3204120055359556736011989480348254676868502460657839 : Int) * 22325453538328474174269673110246567753555090420214773 = (3204120055359556736011989480348254676868502460657839 : Int) * 22325453538328474174269673110246567753555090420214773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH4)) = q11EdgeS002G007082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 3 2 q11EdgeS002G007082P05LogH4 q11EdgeS002G007082P05LogH3 q11EdgeS002G007082P05LogH4_exact hBridge32
theorem q11EdgeS002G007082P05LogH2_exact : hsum (q11EdgeS002G007082P05LogY ^ 2) 2 4 = q11EdgeS002G007082P05LogH2 := by
  have hBridge1 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt2 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge6 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge8 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P05LogH2 = N3.frac (127255481797953355208108765286273061697109685575032820685988070042730197404512) (633583447140183492917298727242409212420815188725554457881223189876741857278185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P05LogH3 = N3.frac (3204120055359556736011989480348254676868502460657839) (22325453538328474174269673110246567753555090420214773) := rfl
  have hInt19 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22325453538328474174269673110246567753555090420214773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126716689428036698583459745448481842484163037745110891576244637975348371455637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33631222339213813384225 : Int) * (3204120055359556736011989480348254676868502460657839 : Int) * (126716689428036698583459745448481842484163037745110891576244637975348371455637 : Int) = (107758473983331324929803967558243842589329565984385821948686413476365189775 : Int) * 5675884219350290773083169 * 22325453538328474174269673110246567753555090420214773 := rfl
  have hBridge23 : ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH3) = N3.frac (107758473983331324929803967558243842589329565984385821948686413476365189775) (126716689428036698583459745448481842484163037745110891576244637975348371455637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126716689428036698583459745448481842484163037745110891576244637975348371455637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (633583447140183492917298727242409212420815188725554457881223189876741857278185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126716689428036698583459745448481842484163037745110891576244637975348371455637 + (107758473983331324929803967558243842589329565984385821948686413476365189775 : Int) * 5) * (633583447140183492917298727242409212420815188725554457881223189876741857278185 : Int) = (127255481797953355208108765286273061697109685575032820685988070042730197404512 : Int) * 5 * 126716689428036698583459745448481842484163037745110891576244637975348371455637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH3)) = N3.frac (127255481797953355208108765286273061697109685575032820685988070042730197404512) (633583447140183492917298727242409212420815188725554457881223189876741857278185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (633583447140183492917298727242409212420815188725554457881223189876741857278185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (633583447140183492917298727242409212420815188725554457881223189876741857278185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127255481797953355208108765286273061697109685575032820685988070042730197404512 : Int) * 633583447140183492917298727242409212420815188725554457881223189876741857278185 = (127255481797953355208108765286273061697109685575032820685988070042730197404512 : Int) * 633583447140183492917298727242409212420815188725554457881223189876741857278185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH3)) = q11EdgeS002G007082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 2 3 q11EdgeS002G007082P05LogH3 q11EdgeS002G007082P05LogH2 q11EdgeS002G007082P05LogH3_exact hBridge32
theorem q11EdgeS002G007082P05LogH1_exact : hsum (q11EdgeS002G007082P05LogY ^ 2) 1 5 = q11EdgeS002G007082P05LogH1 := by
  have hBridge1 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt2 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge6 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge8 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P05LogH1 = N3.frac (240599037431414589386211079550786520949348715354041561224015788955223970968090440978785502018732549191) (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P05LogH2 = N3.frac (127255481797953355208108765286273061697109685575032820685988070042730197404512) (633583447140183492917298727242409212420815188725554457881223189876741857278185) := rfl
  have hInt19 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (633583447140183492917298727242409212420815188725554457881223189876741857278185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33631222339213813384225 : Int) * (127255481797953355208108765286273061697109685575032820685988070042730197404512 : Int) * (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 : Int) = (855951480446149137875870559118630717373900950700644220697321343612976638958863255531845804400924640 : Int) * 5675884219350290773083169 * 633583447140183492917298727242409212420815188725554457881223189876741857278185 := rfl
  have hBridge23 : ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH2) = N3.frac (855951480446149137875870559118630717373900950700644220697321343612976638958863255531845804400924640) (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 + (855951480446149137875870559118630717373900950700644220697321343612976638958863255531845804400924640 : Int) * 3) * (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 : Int) = (240599037431414589386211079550786520949348715354041561224015788955223970968090440978785502018732549191 : Int) * 3 * 719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH2)) = N3.frac (240599037431414589386211079550786520949348715354041561224015788955223970968090440978785502018732549191) (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240599037431414589386211079550786520949348715354041561224015788955223970968090440978785502018732549191 : Int) * 719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 = (240599037431414589386211079550786520949348715354041561224015788955223970968090440978785502018732549191 : Int) * 719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH2)) = q11EdgeS002G007082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 1 4 q11EdgeS002G007082P05LogH2 q11EdgeS002G007082P05LogH1 q11EdgeS002G007082P05LogH2_exact hBridge32
theorem q11EdgeS002G007082P05LogH0_exact : hsum (q11EdgeS002G007082P05LogY ^ 2) 0 6 = q11EdgeS002G007082P05LogH0 := by
  have hBridge1 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt2 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge6 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge8 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P05LogH0 = N3.frac (4090353634464783236888409407021416703838376127670047225494526053490250829804487940265926327190424665213576633688452633411758332) (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P05LogH1 = N3.frac (240599037431414589386211079550786520949348715354041561224015788955223970968090440978785502018732549191) (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653) := rfl
  have hInt19 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33631222339213813384225 : Int) * (240599037431414589386211079550786520949348715354041561224015788955223970968090440978785502018732549191 : Int) * (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 : Int) = (8091639722456730813370542561843422284840772362120488956411059830036247232351680509043622567253274454435766353436688995911975 : Int) * 5675884219350290773083169 * 719229257852905320745005626975003670695924443210022751009955402834832982987394733169760968642994873653 := rfl
  have hBridge23 : ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH1) = N3.frac (8091639722456730813370542561843422284840772362120488956411059830036247232351680509043622567253274454435766353436688995911975) (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 + (8091639722456730813370542561843422284840772362120488956411059830036247232351680509043622567253274454435766353436688995911975 : Int) * 1) * (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 : Int) = (4090353634464783236888409407021416703838376127670047225494526053490250829804487940265926327190424665213576633688452633411758332 : Int) * 1 * 4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH1)) = N3.frac (4090353634464783236888409407021416703838376127670047225494526053490250829804487940265926327190424665213576633688452633411758332) (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4090353634464783236888409407021416703838376127670047225494526053490250829804487940265926327190424665213576633688452633411758332 : Int) * 4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 = (4090353634464783236888409407021416703838376127670047225494526053490250829804487940265926327190424665213576633688452633411758332 : Int) * 4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P05LogY ^ 2) * q11EdgeS002G007082P05LogH1)) = q11EdgeS002G007082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 0 5 q11EdgeS002G007082P05LogH1 q11EdgeS002G007082P05LogH0 q11EdgeS002G007082P05LogH1_exact hBridge32
theorem q11EdgeS002G007082P05LogP0_exact : (q11EdgeS002G007082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P05LogP0 := by
  have hBridge1 : q11EdgeS002G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082P05LogP1_exact : (q11EdgeS002G007082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P05LogP1 := by
  have hBridge1 : q11EdgeS002G007082P05LogP1 = N3.frac (33631222339213813384225) (5675884219350290773083169) := rfl
  have hBridge2 : q11EdgeS002G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt4 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge8 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge10 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33631222339213813384225 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 1 * 5675884219350290773083169 := rfl
  have hBridge15 : (q11EdgeS002G007082P05LogP0 * (q11EdgeS002G007082P05LogY ^ 2)) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33631222339213813384225 : Int) * 5675884219350290773083169 = (33631222339213813384225 : Int) * 5675884219350290773083169 := rfl
  have hBridge19 : (q11EdgeS002G007082P05LogP0 * (q11EdgeS002G007082P05LogY ^ 2)) = q11EdgeS002G007082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 0 q11EdgeS002G007082P05LogP0 q11EdgeS002G007082P05LogP1 q11EdgeS002G007082P05LogP0_exact hBridge19
theorem q11EdgeS002G007082P05LogP2_exact : (q11EdgeS002G007082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P05LogP2 := by
  have hBridge1 : q11EdgeS002G007082P05LogP2 = N3.frac (1131059116029634241848895736567823747478850625) (32215661671469659703130841428927226195606191082561) := rfl
  have hBridge2 : q11EdgeS002G007082P05LogP1 = N3.frac (33631222339213813384225) (5675884219350290773083169) := rfl
  have hBridge3 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt4 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge8 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge10 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge9.trans hBridge8
  have hInt11 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32215661671469659703130841428927226195606191082561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33631222339213813384225 : Int) * (33631222339213813384225 : Int) * (32215661671469659703130841428927226195606191082561 : Int) = (1131059116029634241848895736567823747478850625 : Int) * 5675884219350290773083169 * 5675884219350290773083169 := rfl
  have hBridge15 : (q11EdgeS002G007082P05LogP1 * (q11EdgeS002G007082P05LogY ^ 2)) = N3.frac (1131059116029634241848895736567823747478850625) (32215661671469659703130841428927226195606191082561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32215661671469659703130841428927226195606191082561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32215661671469659703130841428927226195606191082561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1131059116029634241848895736567823747478850625 : Int) * 32215661671469659703130841428927226195606191082561 = (1131059116029634241848895736567823747478850625 : Int) * 32215661671469659703130841428927226195606191082561 := rfl
  have hBridge19 : (q11EdgeS002G007082P05LogP1 * (q11EdgeS002G007082P05LogY ^ 2)) = q11EdgeS002G007082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 1 q11EdgeS002G007082P05LogP1 q11EdgeS002G007082P05LogP2 q11EdgeS002G007082P05LogP1_exact hBridge19
theorem q11EdgeS002G007082P05LogP3_exact : (q11EdgeS002G007082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P05LogP3 := by
  have hBridge1 : q11EdgeS002G007082P05LogP3 = N3.frac (38038900609987263677824744000780307723340156551235886738744506390625) (182852365697022653078585491267650566355213618679813696358217370815798515809) := rfl
  have hBridge2 : q11EdgeS002G007082P05LogP2 = N3.frac (1131059116029634241848895736567823747478850625) (32215661671469659703130841428927226195606191082561) := rfl
  have hBridge3 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt4 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge8 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge10 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge9.trans hBridge8
  have hInt11 : (32215661671469659703130841428927226195606191082561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182852365697022653078585491267650566355213618679813696358217370815798515809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1131059116029634241848895736567823747478850625 : Int) * (33631222339213813384225 : Int) * (182852365697022653078585491267650566355213618679813696358217370815798515809 : Int) = (38038900609987263677824744000780307723340156551235886738744506390625 : Int) * 32215661671469659703130841428927226195606191082561 * 5675884219350290773083169 := rfl
  have hBridge15 : (q11EdgeS002G007082P05LogP2 * (q11EdgeS002G007082P05LogY ^ 2)) = N3.frac (38038900609987263677824744000780307723340156551235886738744506390625) (182852365697022653078585491267650566355213618679813696358217370815798515809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182852365697022653078585491267650566355213618679813696358217370815798515809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182852365697022653078585491267650566355213618679813696358217370815798515809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38038900609987263677824744000780307723340156551235886738744506390625 : Int) * 182852365697022653078585491267650566355213618679813696358217370815798515809 = (38038900609987263677824744000780307723340156551235886738744506390625 : Int) * 182852365697022653078585491267650566355213618679813696358217370815798515809 := rfl
  have hBridge19 : (q11EdgeS002G007082P05LogP2 * (q11EdgeS002G007082P05LogY ^ 2)) = q11EdgeS002G007082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 2 q11EdgeS002G007082P05LogP2 q11EdgeS002G007082P05LogP3 q11EdgeS002G007082P05LogP2_exact hBridge19
theorem q11EdgeS002G007082P05LogP4_exact : (q11EdgeS002G007082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P05LogP4 := by
  have hBridge1 : q11EdgeS002G007082P05LogP4 = N3.frac (1279294723953737614778762623047102047137742808336745816039599149687795521510881671062890625) (1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721) := rfl
  have hBridge2 : q11EdgeS002G007082P05LogP3 = N3.frac (38038900609987263677824744000780307723340156551235886738744506390625) (182852365697022653078585491267650566355213618679813696358217370815798515809) := rfl
  have hBridge3 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt4 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge8 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge10 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge9.trans hBridge8
  have hInt11 : (182852365697022653078585491267650566355213618679813696358217370815798515809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38038900609987263677824744000780307723340156551235886738744506390625 : Int) * (33631222339213813384225 : Int) * (1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721 : Int) = (1279294723953737614778762623047102047137742808336745816039599149687795521510881671062890625 : Int) * 182852365697022653078585491267650566355213618679813696358217370815798515809 * 5675884219350290773083169 := rfl
  have hBridge15 : (q11EdgeS002G007082P05LogP3 * (q11EdgeS002G007082P05LogY ^ 2)) = N3.frac (1279294723953737614778762623047102047137742808336745816039599149687795521510881671062890625) (1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1279294723953737614778762623047102047137742808336745816039599149687795521510881671062890625 : Int) * 1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721 = (1279294723953737614778762623047102047137742808336745816039599149687795521510881671062890625 : Int) * 1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721 := rfl
  have hBridge19 : (q11EdgeS002G007082P05LogP3 * (q11EdgeS002G007082P05LogY ^ 2)) = q11EdgeS002G007082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 3 q11EdgeS002G007082P05LogP3 q11EdgeS002G007082P05LogP4 q11EdgeS002G007082P05LogP3_exact hBridge19
theorem q11EdgeS002G007082P05LogP5_exact : (q11EdgeS002G007082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P05LogP5 := by
  have hBridge1 : q11EdgeS002G007082P05LogP5 = N3.frac (43024245298671309207041833882753461228003125816048807587533886597936629599508098600069977456667151772342275390625) (5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849) := rfl
  have hBridge2 : q11EdgeS002G007082P05LogP4 = N3.frac (1279294723953737614778762623047102047137742808336745816039599149687795521510881671062890625) (1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721) := rfl
  have hBridge3 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt4 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge8 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge10 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge9.trans hBridge8
  have hInt11 : (1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1279294723953737614778762623047102047137742808336745816039599149687795521510881671062890625 : Int) * (33631222339213813384225 : Int) * (5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849 : Int) = (43024245298671309207041833882753461228003125816048807587533886597936629599508098600069977456667151772342275390625 : Int) * 1037848856930599308434351554076484373298592270144332974040339686630350624801435401399366477118318721 * 5675884219350290773083169 := rfl
  have hBridge15 : (q11EdgeS002G007082P05LogP4 * (q11EdgeS002G007082P05LogY ^ 2)) = N3.frac (43024245298671309207041833882753461228003125816048807587533886597936629599508098600069977456667151772342275390625) (5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43024245298671309207041833882753461228003125816048807587533886597936629599508098600069977456667151772342275390625 : Int) * 5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849 = (43024245298671309207041833882753461228003125816048807587533886597936629599508098600069977456667151772342275390625 : Int) * 5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849 := rfl
  have hBridge19 : (q11EdgeS002G007082P05LogP4 * (q11EdgeS002G007082P05LogY ^ 2)) = q11EdgeS002G007082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 4 q11EdgeS002G007082P05LogP4 q11EdgeS002G007082P05LogP5 q11EdgeS002G007082P05LogP4_exact hBridge19
theorem q11EdgeS002G007082P05LogP6_exact : (q11EdgeS002G007082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P05LogP6 := by
  have hBridge1 : q11EdgeS002G007082P05LogP6 = N3.frac (1446957959616489420713277158302654327784410886713019935121790205240085566908717591726849185760866665875330436481113659828181465087890625) (33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481) := rfl
  have hBridge2 : q11EdgeS002G007082P05LogP5 = N3.frac (43024245298671309207041833882753461228003125816048807587533886597936629599508098600069977456667151772342275390625) (5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849) := rfl
  have hBridge3 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hInt4 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge8 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge10 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge9.trans hBridge8
  have hInt11 : (5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43024245298671309207041833882753461228003125816048807587533886597936629599508098600069977456667151772342275390625 : Int) * (33631222339213813384225 : Int) * (33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481 : Int) = (1446957959616489420713277158302654327784410886713019935121790205240085566908717591726849185760866665875330436481113659828181465087890625 : Int) * 5890709949123126271392552473967638212919964437673775954600454536306225948877541500370682113453349770215210486774914782706849 * 5675884219350290773083169 := rfl
  have hBridge15 : (q11EdgeS002G007082P05LogP5 * (q11EdgeS002G007082P05LogY ^ 2)) = N3.frac (1446957959616489420713277158302654327784410886713019935121790205240085566908717591726849185760866665875330436481113659828181465087890625) (33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1446957959616489420713277158302654327784410886713019935121790205240085566908717591726849185760866665875330436481113659828181465087890625 : Int) * 33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481 = (1446957959616489420713277158302654327784410886713019935121790205240085566908717591726849185760866665875330436481113659828181465087890625 : Int) * 33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481 := rfl
  have hBridge19 : (q11EdgeS002G007082P05LogP5 * (q11EdgeS002G007082P05LogY ^ 2)) = q11EdgeS002G007082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05LogY ^ 2) 5 q11EdgeS002G007082P05LogP5 q11EdgeS002G007082P05LogP6 q11EdgeS002G007082P05LogP5_exact hBridge19
def q11EdgeS002G007082P05LogPositive : QI := ⟨((931730617175 : Rat) / 1099511627776), ((931730617177 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P05LogPositive_exact : logPos q11EdgeS002G007082P05LogArgument q11EdgeS002G007082P05LogK = q11EdgeS002G007082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082P05LogArgument q11EdgeS002G007082P05LogK q11EdgeS002G007082P05LogDown q11EdgeS002G007082P05LogUp q11EdgeS002G007082P05LogY q11EdgeS002G007082P05LogH0 q11EdgeS002G007082P05LogP6 q11EdgeS002G007082P05LogPositive
    q11EdgeS002G007082P05LogDown_exact q11EdgeS002G007082P05LogUp_exact q11EdgeS002G007082P05LogY_exact q11EdgeS002G007082P05LogH0_exact q11EdgeS002G007082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P05LogDown = N3.frac (1282899801711) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082P05LogUp = N3.frac (80181237607) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G007082P05LogY = N3.frac (183388173935) (2382411429487) := rfl
  have hBridge7 : q11EdgeS002G007082P05LogH0 = N3.frac (4090353634464783236888409407021416703838376127670047225494526053490250829804487940265926327190424665213576633688452633411758332) (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357) := rfl
  have hBridge8 : q11EdgeS002G007082P05LogP6 = N3.frac (1446957959616489420713277158302654327784410886713019935121790205240085566908717591726849185760866665875330436481113659828181465087890625) (33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1282899801711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282899801710 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2382411429487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382411429486 rfl
  have hInt15 : (0 : Int) * 2382411429487 ≤ (183388173935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183388173935 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G007082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183388173935 : Int) * (4090353634464783236888409407021416703838376127670047225494526053490250829804487940265926327190424665213576633688452633411758332 : Int) * (9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 : Int) = (750122483772887078878563932520333776753626503429106386878654310287859233002963516433097587444693318370701535622309732137124329463001476420 : Int) * 2382411429487 * 4082261994742326506075038864459573281553535355307926736538114993660214582572136259756882704623171390759140867335015944415846357 := rfl
  have hBridge21 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0) = N3.frac (750122483772887078878563932520333776753626503429106386878654310287859233002963516433097587444693318370701535622309732137124329463001476420) (9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (750122483772887078878563932520333776753626503429106386878654310287859233002963516433097587444693318370701535622309732137124329463001476420 : Int) * (9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 : Int) = (1500244967545774157757127865040667553507253006858212773757308620575718466005927032866195174889386636741403071244619464274248658926002952840 : Int) * 1 * 9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) = N3.frac (1500244967545774157757127865040667553507253006858212773757308620575718466005927032866195174889386636741403071244619464274248658926002952840) (9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79655896700669524228387673560570168001161319402852195044737390219521951778086905196946634132318434348714473539892617449651288573965355224455370058827775857571247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183388173935 : Int) * (1446957959616489420713277158302654327784410886713019935121790205240085566908717591726849185760866665875330436481113659828181465087890625 : Int) * (79655896700669524228387673560570168001161319402852195044737390219521951778086905196946634132318434348714473539892617449651288573965355224455370058827775857571247 : Int) = (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375 : Int) * 2382411429487 * 33434987640997706633828354770663652330828421625129281443393978176130166812724568221146562258462057826554966286790907125044738359534023056167222924481 := rfl
  have hBridge31 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) = N3.frac (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375) (79655896700669524228387673560570168001161319402852195044737390219521951778086905196946634132318434348714473539892617449651288573965355224455370058827775857571247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2382411429487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (183388173935 : Int) * (183388173935 : Int) * (5675884219350290773083169 : Int) = (33631222339213813384225 : Int) * 2382411429487 * 2382411429487 := rfl
  have hBridge36 : (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) = N3.frac (33631222339213813384225) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G007082P05LogY ^ 2) = (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogY) := pow_two q11EdgeS002G007082P05LogY
  have hBridge38 : (q11EdgeS002G007082P05LogY ^ 2) = N3.frac (33631222339213813384225) (5675884219350290773083169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5675884219350290773083169 - (33631222339213813384225 : Int) * 1) * (5675884219350290773083169 : Int) = (5642252997011076959698944 : Int) * 1 * 5675884219350290773083169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2)) = N3.frac (5642252997011076959698944) (5675884219350290773083169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (79655896700669524228387673560570168001161319402852195044737390219521951778086905196946634132318434348714473539892617449651288573965355224455370058827775857571247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5675884219350290773083169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79183912941128298597139309303059862955475758601363803722197807483702678175372948073895996240328054700377403413881559579439378490794857589936063252904052179075072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5642252997011076959698944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375 : Int) * 5675884219350290773083169 * (79183912941128298597139309303059862955475758601363803722197807483702678175372948073895996240328054700377403413881559579439378490794857589936063252904052179075072 : Int) = (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375 : Int) * 79655896700669524228387673560570168001161319402852195044737390219521951778086905196946634132318434348714473539892617449651288573965355224455370058827775857571247 * (5642252997011076959698944 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))) = N3.frac (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375) (79183912941128298597139309303059862955475758601363803722197807483702678175372948073895996240328054700377403413881559579439378490794857589936063252904052179075072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79183912941128298597139309303059862955475758601363803722197807483702678175372948073895996240328054700377403413881559579439378490794857589936063252904052179075072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39591956470564149298569654651529931477737879300681901861098903741851339087686474036947998120164027350188701706940779789719689245397428794968031626452026089537536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375 : Int) * (39591956470564149298569654651529931477737879300681901861098903741851339087686474036947998120164027350188701706940779789719689245397428794968031626452026089537536 : Int) = (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375 : Int) * 1 * 79183912941128298597139309303059862955475758601363803722197807483702678175372948073895996240328054700377403413881559579439378490794857589936063252904052179075072 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2)))) = N3.frac (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375) (39591956470564149298569654651529931477737879300681901861098903741851339087686474036947998120164027350188701706940779789719689245397428794968031626452026089537536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G007082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G007082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G007082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G007082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((80181237607 : Int) * 1099511627776 - (1282899801711 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G007082P05LogUp - q11EdgeS002G007082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1282899801711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1282899801711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1282899801711 : Int) = (1 : Int) * 1099511627776 * (1282899801711 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G007082P05LogUp - q11EdgeS002G007082P05LogDown) / q11EdgeS002G007082P05LogDown) = N3.frac (1) (1282899801711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39591956470564149298569654651529931477737879300681901861098903741851339087686474036947998120164027350188701706940779789719689245397428794968031626452026089537536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1500244967545774157757127865040667553507253006858212773757308620575718466005927032866195174889386636741403071244619464274248658926002952840 : Int) * 39591956470564149298569654651529931477737879300681901861098903741851339087686474036947998120164027350188701706940779789719689245397428794968031626452026089537536 - (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375 : Int) * 9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859) * (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 : Int) = (128253964611902459808104250561948847930919302686407789371531192274043823907044976665840728567903857725491259851550691630938970297065867514843132138204366057707685 : Int) * 9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 * 39591956470564149298569654651529931477737879300681901861098903741851339087686474036947998120164027350188701706940779789719689245397428794968031626452026089537536 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))))) = N3.frac (128253964611902459808104250561948847930919302686407789371531192274043823907044976665840728567903857725491259851550691630938970297065867514843132138204366057707685) (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G007082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((128253964611902459808104250561948847930919302686407789371531192274043823907044976665840728567903857725491259851550691630938970297065867514843132138204366057707685 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256) * (396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 : Int) = (335959471521758342482843714849997587673656654119648986378581073355541100964904338474772947563971066559626791714382727306999191579488478482922538945759632819931039312545669069801 : Int) * 831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))))) + ((q11EdgeS002G007082P05LogK : Rat) * L2.lo)) = N3.frac (335959471521758342482843714849997587673656654119648986378581073355541100964904338474772947563971066559626791714382727306999191579488478482922538945759632819931039312545669069801) (396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39591956470564149298569654651529931477737879300681901861098903741851339087686474036947998120164027350188701706940779789719689245397428794968031626452026089537536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1500244967545774157757127865040667553507253006858212773757308620575718466005927032866195174889386636741403071244619464274248658926002952840 : Int) * 39591956470564149298569654651529931477737879300681901861098903741851339087686474036947998120164027350188701706940779789719689245397428794968031626452026089537536 + (265354977974781467779853863270669701235908046874034880291237277567148160378538981979397735487826941437888627110997941191074964734281215999755859375 : Int) * 9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859) * (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 : Int) = (128253964611913604717179191383595601793176670813859697509499901739016055872702796888576627205146992430381748583091082953277632210595892663361971949276355803801435 : Int) * 9725627634434518169562323530766213221427989693957752189458037375706419766024846143902740475408276536721886655859616360265693854555331328859 * 39591956470564149298569654651529931477737879300681901861098903741851339087686474036947998120164027350188701706940779789719689245397428794968031626452026089537536 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))))) = N3.frac (128253964611913604717179191383595601793176670813859697509499901739016055872702796888576627205146992430381748583091082953277632210595892663361971949276355803801435) (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1282899801711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((128253964611913604717179191383595601793176670813859697509499901739016055872702796888576627205146992430381748583091082953277632210595892663361971949276355803801435 : Int) * 1282899801711 + (1 : Int) * 831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256) * (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 : Int) = (128253964612561692030602242616437887752133853039047320641110255689416361001321537062809058698755626304172259748731921100913388568948535905657257533643190243485531 : Int) * 831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 * 1282899801711 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))))) + ((q11EdgeS002G007082P05LogUp - q11EdgeS002G007082P05LogDown) / q11EdgeS002G007082P05LogDown)) = N3.frac (128253964612561692030602242616437887752133853039047320641110255689416361001321537062809058698755626304172259748731921100913388568948535905657257533643190243485531) (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G007082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((128253964612561692030602242616437887752133853039047320641110255689416361001321537062809058698755626304172259748731921100913388568948535905657257533643190243485531 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256) * (396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 : Int) = (335959471522072688902812044823395265551313835430456052261555487647250455858283376987740633383450620036655117681076926890209364713209078976543525345215738142994019327420839085079 : Int) * 831431085881847135269962747682128561032495465314319939083076978578878120841415954775907960523444574353962735845756375584113474153346004694328664155492547880288256 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))))) + ((q11EdgeS002G007082P05LogUp - q11EdgeS002G007082P05LogDown) / q11EdgeS002G007082P05LogDown)) + ((q11EdgeS002G007082P05LogK : Rat) * L2.hi)) = N3.frac (335959471522072688902812044823395265551313835430456052261555487647250455858283376987740633383450620036655117681076926890209364713209078976543525345215738142994019327420839085079) (396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (931730617175 : Int) * 396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 ≤ (335959471521758342482843714849997587673656654119648986378581073355541100964904338474772947563971066559626791714382727306999191579488478482922538945759632819931039312545669069801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190597586021793071487589807663529367863521231474185580869393748835842297171465165053176046705242430673668789886300331523736414982120488263315957462319212204536617275913274392576 rfl
  have hInt114 : (335959471521758342482843714849997587673656654119648986378581073355541100964904338474772947563971066559626791714382727306999191579488478482922538945759632819931039312545669069801 : Int) * 1099511627776 < ((931730617175 : Int)+1) * 396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205859650211845279604730991058799085692775815813907956977685041151186836072770805813937047874189377013119166277943545688842107773190526243180788675057834323463382724086725607423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))))) + ((q11EdgeS002G007082P05LogK : Rat) * L2.lo))) = N3.frac (931730617175) 1099511627776 := root129_rdn_cert (931730617175 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((931730617177 : Int)-1) * 396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 < (335959471522072688902812044823395265551313835430456052261555487647250455858283376987740633383450620036655117681076926890209364713209078976543525345215738142994019327420839085079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139767893693091319814040589582553318648666573457765025459865859154870724278123914049779284802865929887148979074894676091078256152209334217558936147217675997291494218973843554303 rfl
  have hInt118 : (335959471522072688902812044823395265551313835430456052261555487647250455858283376987740633383450620036655117681076926890209364713209078976543525345215738142994019327420839085079 : Int) * 1099511627776 ≤ (931730617177 : Int) * 396457236233638351092320798722328453556297047288093537847078789987029133244235970867113094579431807686787956164243877212578522755311014506496746137377046528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256689342540547031278280209139775134907630473830328512387212930832158408966112056817333809776565877799638977089349201121500266603101680288937809990159370530708505781026156445696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))))) + ((q11EdgeS002G007082P05LogUp - q11EdgeS002G007082P05LogDown) / q11EdgeS002G007082P05LogDown)) + ((q11EdgeS002G007082P05LogK : Rat) * L2.hi))) = N3.frac (931730617177) 1099511627776 := root129_rup_cert (931730617177 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G007082P05LogPositive.lo = N3.frac (931730617175) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G007082P05LogPositive.hi = N3.frac (931730617177) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (931730617175 : Int) * 1099511627776 = (931730617175 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))))) + ((q11EdgeS002G007082P05LogK : Rat) * L2.lo))) = q11EdgeS002G007082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (931730617177 : Int) * 1099511627776 = (931730617177 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P05LogY * q11EdgeS002G007082P05LogP6) / ((1 : Rat) - (q11EdgeS002G007082P05LogY ^ 2))))) + ((q11EdgeS002G007082P05LogUp - q11EdgeS002G007082P05LogDown) / q11EdgeS002G007082P05LogDown)) + ((q11EdgeS002G007082P05LogK : Rat) * L2.hi))) = q11EdgeS002G007082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G007082P05LogValue : QI := ⟨((931730617175 : Rat) / 1099511627776), ((931730617177 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P05LogValue_exact : logI q11EdgeS002G007082P05LogArgument = q11EdgeS002G007082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082P05LogArgument q11EdgeS002G007082P05LogK q11EdgeS002G007082P05LogPositive q11EdgeS002G007082P05LogValue q11EdgeS002G007082P05LogK_exact q11EdgeS002G007082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P05LogArgument = N3.frac (919809699336409268531965971586237080610169) (394162294830939864123052426098217506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (394162294830939864123052426098217506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394162294830939864123052426098217506249999 rfl
  have hInt7 : (0 : Int) * 394162294830939864123052426098217506250000 < (919809699336409268531965971586237080610169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919809699336409268531965971586237080610168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P05LogPositive.lo = N3.frac (931730617175) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G007082P05LogPositive.hi = N3.frac (931730617177) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G007082P05LogValue.lo = N3.frac (931730617175) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G007082P05LogValue.hi = N3.frac (931730617177) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (931730617175 : Int) * 1099511627776 = (931730617175 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G007082P05LogPositive.lo = q11EdgeS002G007082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (931730617177 : Int) * 1099511627776 = (931730617177 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G007082P05LogPositive.hi = q11EdgeS002G007082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082P05AtanMagnitude : Rat := ((954230390518860421237 : Rat) / 96198030887500000000)
def q11EdgeS002G007082P05AtanReduced : Rat := ((96198030887500000000 : Rat) / 954230390518860421237)
def q11EdgeS002G007082P05AtanRatio : Rat := ((96198030887500000000 : Rat) / 954230390518860421237)
def q11EdgeS002G007082P05AtanDown : Rat := ((27711036711 : Rat) / 274877906944)
def q11EdgeS002G007082P05AtanUp : Rat := ((110844146845 : Rat) / 1099511627776)
def q11EdgeS002G007082P05AtanIndex : Nat := 0
theorem q11EdgeS002G007082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082P05AtanArgument = q11EdgeS002G007082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082P05AtanArgument = N3.frac (954230390518860421237) (96198030887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (96198030887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96198030887499999999 rfl
  have hInt5 : (0 : Int) * 96198030887500000000 ≤ (954230390518860421237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954230390518860421237 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082P05AtanMagnitude = N3.frac (954230390518860421237) (96198030887500000000) := rfl
  have hInt8 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (954230390518860421237 : Int) * 96198030887500000000 = (954230390518860421237 : Int) * 96198030887500000000 := rfl
  have hBridge11 : q11EdgeS002G007082P05AtanArgument = q11EdgeS002G007082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082P05AtanMagnitude = q11EdgeS002G007082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G007082P05AtanMagnitude = N3.frac (954230390518860421237) (96198030887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (96198030887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96198030887499999999 rfl
  have hInt5 : (1 : Int) * 96198030887500000000 < (954230390518860421237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 858032359631360421236 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 96198030887500000000 * (954230390518860421237 : Int) = (96198030887500000000 : Int) * 1 * (954230390518860421237 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082P05AtanMagnitude) = N3.frac (96198030887500000000) (954230390518860421237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082P05AtanReduced = N3.frac (96198030887500000000) (954230390518860421237) := rfl
  have hInt14 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (96198030887500000000 : Int) * 954230390518860421237 = (96198030887500000000 : Int) * 954230390518860421237 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082P05AtanMagnitude) = q11EdgeS002G007082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082P05AtanIndex_exact : atIdx q11EdgeS002G007082P05AtanReduced = q11EdgeS002G007082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G007082P05AtanReduced = N3.frac (96198030887500000000) (954230390518860421237) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (954230390518860421237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954230390518860421236 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (96198030887500000000 : Int) * 8 < (1 : Int) * 954230390518860421237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184646143418860421236 rfl
  have hBridge13 : q11EdgeS002G007082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082P05AtanIndex]
theorem q11EdgeS002G007082P05AtanRatio_exact : (q11EdgeS002G007082P05AtanReduced - (q11EdgeS002G007082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082P05AtanReduced * ((q11EdgeS002G007082P05AtanIndex : Rat) / 4)) = q11EdgeS002G007082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G007082P05AtanReduced = N3.frac (96198030887500000000) (954230390518860421237) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((96198030887500000000 : Int) * 1 - (0 : Int) * 954230390518860421237) * (954230390518860421237 : Int) = (96198030887500000000 : Int) * 954230390518860421237 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082P05AtanReduced - ((q11EdgeS002G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (96198030887500000000) (954230390518860421237) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96198030887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 954230390518860421237 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082P05AtanReduced * ((q11EdgeS002G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082P05AtanReduced * ((q11EdgeS002G007082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (96198030887500000000 : Int) * 1 * (954230390518860421237 : Int) = (96198030887500000000 : Int) * 954230390518860421237 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P05AtanReduced - ((q11EdgeS002G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P05AtanReduced * ((q11EdgeS002G007082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (96198030887500000000) (954230390518860421237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082P05AtanRatio = N3.frac (96198030887500000000) (954230390518860421237) := rfl
  have hInt35 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (954230390518860421237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (96198030887500000000 : Int) * 954230390518860421237 = (96198030887500000000 : Int) * 954230390518860421237 := rfl
  have hBridge38 : ((q11EdgeS002G007082P05AtanReduced - ((q11EdgeS002G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P05AtanReduced * ((q11EdgeS002G007082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082P05AtanDown_exact : rdn q11EdgeS002G007082P05AtanRatio = q11EdgeS002G007082P05AtanDown := by
  have hBridge1 : q11EdgeS002G007082P05AtanRatio = N3.frac (96198030887500000000) (954230390518860421237) := rfl
  have hInt2 : 0 < (954230390518860421237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (110844146844 : Int) * 954230390518860421237 ≤ (96198030887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281021048066275873972 rfl
  have hInt4 : (96198030887500000000 : Int) * 1099511627776 < ((110844146844 : Int)+1) * 954230390518860421237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673209342452584547264 rfl
  have hBridge5 : (rdn q11EdgeS002G007082P05AtanRatio) = N3.frac (110844146844) 1099511627776 := root129_rdn_cert (110844146844 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110844146844 : Int) * 274877906944 = (27711036711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082P05AtanRatio) = q11EdgeS002G007082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082P05AtanUp_exact : rup q11EdgeS002G007082P05AtanRatio = q11EdgeS002G007082P05AtanUp := by
  have hBridge1 : q11EdgeS002G007082P05AtanRatio = N3.frac (96198030887500000000) (954230390518860421237) := rfl
  have hInt2 : 0 < (954230390518860421237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((110844146845 : Int)-1) * 954230390518860421237 < (96198030887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281021048066275873971 rfl
  have hInt4 : (96198030887500000000 : Int) * 1099511627776 ≤ (110844146845 : Int) * 954230390518860421237 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673209342452584547265 rfl
  have hBridge5 : (rup q11EdgeS002G007082P05AtanRatio) = N3.frac (110844146845) 1099511627776 := root129_rup_cert (110844146845 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P05AtanUp = N3.frac (110844146845) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110844146845 : Int) * 1099511627776 = (110844146845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082P05AtanRatio) = q11EdgeS002G007082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082P05AtanH0 : Rat := ((944918306324915976967463220258456395921121307289734833786891864039665533200303564660827018571104227018656792260094157 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G007082P05AtanH1 : Rat := ((12472175967940728586125611481330925471566442505883833201369117930566187247142791320299210738729 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G007082P05AtanH2 : Rat := ((32975427525346108972897101870245767021972469437052545842644012394320237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G007082P05AtanH3 : Rat := ((62306624290417290226524869890340184458975284775 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G007082P05AtanH4 : Rat := ((824225386984672050332807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G007082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P05AtanP1 : Rat := ((767901555598389697521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G007082P05AtanP2 : Rat := ((589672799090426783802781320409273873545441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G007082P05AtanP3 : Rat := ((452810659715595440779886476353777820354631884174859443838551761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G007082P05AtanP4 : Rat := ((347714009987138830427284853610219655300888104218101308952755515491129630423491884481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G007082P05AtanP5 : Rat := ((267010129172477919146011331354851731934240072479949371218093148357638574102976215930554095842183864071601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G007082P05AtanP6 : Rat := ((205037493552072767745948573470844116949814340388598721713919993339265259549788090628409943965373470769423085413427301876201121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G007082P05AtanH6_exact : hsum (-q11EdgeS002G007082P05AtanDown ^ 2) 6 0 = q11EdgeS002G007082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge8 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (-767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082P05AtanH5_exact : hsum (-q11EdgeS002G007082P05AtanDown ^ 2) 5 1 = q11EdgeS002G007082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge8 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (-767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-767901555598389697521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH6)) = q11EdgeS002G007082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P05AtanDown ^ 2) 5 0 q11EdgeS002G007082P05AtanH6 q11EdgeS002G007082P05AtanH5 q11EdgeS002G007082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a56b37c9185451fb : q11EdgeS002G007082P05AtanH4 = N3.frac (824225386984672050332807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanH4_exact : hsum (-q11EdgeS002G007082P05AtanDown ^ 2) 4 2 = q11EdgeS002G007082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge8 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (-767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P05AtanH4 = N3.frac (824225386984672050332807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a56b37c9185451fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-767901555598389697521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-767901555598389697521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH5) = N3.frac (-767901555598389697521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-767901555598389697521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824225386984672050332807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH5)) = N3.frac (824225386984672050332807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824225386984672050332807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824225386984672050332807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH5)) = q11EdgeS002G007082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P05AtanDown ^ 2) 4 1 q11EdgeS002G007082P05AtanH5 q11EdgeS002G007082P05AtanH4 q11EdgeS002G007082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8f0b30f86bda05f5 : q11EdgeS002G007082P05AtanH3 = N3.frac (62306624290417290226524869890340184458975284775) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanH3_exact : hsum (-q11EdgeS002G007082P05AtanDown ^ 2) 3 3 = q11EdgeS002G007082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge8 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (-767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P05AtanH3 = N3.frac (62306624290417290226524869890340184458975284775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f0b30f86bda05f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P05AtanH4 = N3.frac (824225386984672050332807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a56b37c9185451fb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-767901555598389697521 : Int) * (824225386984672050332807 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-70324884092134934291387537919657363123652383 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH4) = N3.frac (-70324884092134934291387537919657363123652383) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-70324884092134934291387537919657363123652383 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62306624290417290226524869890340184458975284775 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH4)) = N3.frac (62306624290417290226524869890340184458975284775) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62306624290417290226524869890340184458975284775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62306624290417290226524869890340184458975284775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH4)) = q11EdgeS002G007082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P05AtanDown ^ 2) 3 2 q11EdgeS002G007082P05AtanH4 q11EdgeS002G007082P05AtanH3 q11EdgeS002G007082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_06efae5693428c2b : q11EdgeS002G007082P05AtanH2 = N3.frac (32975427525346108972897101870245767021972469437052545842644012394320237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanH2_exact : hsum (-q11EdgeS002G007082P05AtanDown ^ 2) 2 4 = q11EdgeS002G007082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge8 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (-767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P05AtanH2 = N3.frac (32975427525346108972897101870245767021972469437052545842644012394320237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_06efae5693428c2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P05AtanH3 = N3.frac (62306624290417290226524869890340184458975284775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f0b30f86bda05f5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-767901555598389697521 : Int) * (62306624290417290226524869890340184458975284775 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-47845353716695850826532143392483593589698498303487890815127086542775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH3) = N3.frac (-47845353716695850826532143392483593589698498303487890815127086542775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-47845353716695850826532143392483593589698498303487890815127086542775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32975427525346108972897101870245767021972469437052545842644012394320237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH3)) = N3.frac (32975427525346108972897101870245767021972469437052545842644012394320237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32975427525346108972897101870245767021972469437052545842644012394320237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32975427525346108972897101870245767021972469437052545842644012394320237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH3)) = q11EdgeS002G007082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P05AtanDown ^ 2) 2 3 q11EdgeS002G007082P05AtanH3 q11EdgeS002G007082P05AtanH2 q11EdgeS002G007082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_65c9667b68df0ff5 : q11EdgeS002G007082P05AtanH1 = N3.frac (12472175967940728586125611481330925471566442505883833201369117930566187247142791320299210738729) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanH1_exact : hsum (-q11EdgeS002G007082P05AtanDown ^ 2) 1 5 = q11EdgeS002G007082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge8 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (-767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P05AtanH1 = N3.frac (12472175967940728586125611481330925471566442505883833201369117930566187247142791320299210738729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65c9667b68df0ff5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P05AtanH2 = N3.frac (32975427525346108972897101870245767021972469437052545842644012394320237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_06efae5693428c2b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-767901555598389697521 : Int) * (32975427525346108972897101870245767021972469437052545842644012394320237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-25321882093235235096004653090281333503534266366111367516502412485600519799787596596839032477 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH2) = N3.frac (-25321882093235235096004653090281333503534266366111367516502412485600519799787596596839032477) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-25321882093235235096004653090281333503534266366111367516502412485600519799787596596839032477 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12472175967940728586125611481330925471566442505883833201369117930566187247142791320299210738729 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH2)) = N3.frac (12472175967940728586125611481330925471566442505883833201369117930566187247142791320299210738729) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12472175967940728586125611481330925471566442505883833201369117930566187247142791320299210738729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12472175967940728586125611481330925471566442505883833201369117930566187247142791320299210738729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH2)) = q11EdgeS002G007082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P05AtanDown ^ 2) 1 4 q11EdgeS002G007082P05AtanH2 q11EdgeS002G007082P05AtanH1 q11EdgeS002G007082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32c55967dd7ec8cc : q11EdgeS002G007082P05AtanH0 = N3.frac (944918306324915976967463220258456395921121307289734833786891864039665533200303564660827018571104227018656792260094157) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanH0_exact : hsum (-q11EdgeS002G007082P05AtanDown ^ 2) 0 6 = q11EdgeS002G007082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge8 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (-767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P05AtanH0 = N3.frac (944918306324915976967463220258456395921121307289734833786891864039665533200303564660827018571104227018656792260094157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_32c55967dd7ec8cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P05AtanH1 = N3.frac (12472175967940728586125611481330925471566442505883833201369117930566187247142791320299210738729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65c9667b68df0ff5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-767901555598389697521 : Int) * (12472175967940728586125611481330925471566442505883833201369117930566187247142791320299210738729 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3192467775826179078001182151249311263609918905839976660613945999997146926348065676328763187064055588252693756663603 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH1) = N3.frac (-3192467775826179078001182151249311263609918905839976660613945999997146926348065676328763187064055588252693756663603) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3192467775826179078001182151249311263609918905839976660613945999997146926348065676328763187064055588252693756663603 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944918306324915976967463220258456395921121307289734833786891864039665533200303564660827018571104227018656792260094157 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH1)) = N3.frac (944918306324915976967463220258456395921121307289734833786891864039665533200303564660827018571104227018656792260094157) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944918306324915976967463220258456395921121307289734833786891864039665533200303564660827018571104227018656792260094157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944918306324915976967463220258456395921121307289734833786891864039665533200303564660827018571104227018656792260094157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P05AtanDown ^ 2)) * q11EdgeS002G007082P05AtanH1)) = q11EdgeS002G007082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P05AtanDown ^ 2) 0 5 q11EdgeS002G007082P05AtanH1 q11EdgeS002G007082P05AtanH0 q11EdgeS002G007082P05AtanH1_exact hBridge33
theorem q11EdgeS002G007082P05AtanP0_exact : (q11EdgeS002G007082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_88c350d41e69f10e : q11EdgeS002G007082P05AtanP1 = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanP1_exact : (q11EdgeS002G007082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G007082P05AtanP1 = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_88c350d41e69f10e
  have hBridge2 : q11EdgeS002G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge10 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (767901555598389697521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P05AtanP0 * (q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (767901555598389697521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (767901555598389697521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P05AtanP0 * (q11EdgeS002G007082P05AtanDown ^ 2)) = q11EdgeS002G007082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05AtanDown ^ 2) 0 q11EdgeS002G007082P05AtanP0 q11EdgeS002G007082P05AtanP1 q11EdgeS002G007082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0e0fe5720315c79c : q11EdgeS002G007082P05AtanP2 = N3.frac (589672799090426783802781320409273873545441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanP2_exact : (q11EdgeS002G007082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G007082P05AtanP2 = N3.frac (589672799090426783802781320409273873545441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0e0fe5720315c79c
  have hBridge2 : q11EdgeS002G007082P05AtanP1 = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_88c350d41e69f10e
  have hBridge3 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge10 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (767901555598389697521 : Int) * (767901555598389697521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (589672799090426783802781320409273873545441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P05AtanP1 * (q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (589672799090426783802781320409273873545441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (589672799090426783802781320409273873545441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (589672799090426783802781320409273873545441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P05AtanP1 * (q11EdgeS002G007082P05AtanDown ^ 2)) = q11EdgeS002G007082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05AtanDown ^ 2) 1 q11EdgeS002G007082P05AtanP1 q11EdgeS002G007082P05AtanP2 q11EdgeS002G007082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e33e6c242639f60b : q11EdgeS002G007082P05AtanP3 = N3.frac (452810659715595440779886476353777820354631884174859443838551761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanP3_exact : (q11EdgeS002G007082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G007082P05AtanP3 = N3.frac (452810659715595440779886476353777820354631884174859443838551761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e33e6c242639f60b
  have hBridge2 : q11EdgeS002G007082P05AtanP2 = N3.frac (589672799090426783802781320409273873545441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0e0fe5720315c79c
  have hBridge3 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge10 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (589672799090426783802781320409273873545441 : Int) * (767901555598389697521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (452810659715595440779886476353777820354631884174859443838551761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P05AtanP2 * (q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (452810659715595440779886476353777820354631884174859443838551761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452810659715595440779886476353777820354631884174859443838551761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (452810659715595440779886476353777820354631884174859443838551761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P05AtanP2 * (q11EdgeS002G007082P05AtanDown ^ 2)) = q11EdgeS002G007082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05AtanDown ^ 2) 2 q11EdgeS002G007082P05AtanP2 q11EdgeS002G007082P05AtanP3 q11EdgeS002G007082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7cfd525ff8cb30d : q11EdgeS002G007082P05AtanP4 = N3.frac (347714009987138830427284853610219655300888104218101308952755515491129630423491884481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanP4_exact : (q11EdgeS002G007082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G007082P05AtanP4 = N3.frac (347714009987138830427284853610219655300888104218101308952755515491129630423491884481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f7cfd525ff8cb30d
  have hBridge2 : q11EdgeS002G007082P05AtanP3 = N3.frac (452810659715595440779886476353777820354631884174859443838551761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e33e6c242639f60b
  have hBridge3 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge10 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452810659715595440779886476353777820354631884174859443838551761 : Int) * (767901555598389697521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (347714009987138830427284853610219655300888104218101308952755515491129630423491884481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P05AtanP3 * (q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (347714009987138830427284853610219655300888104218101308952755515491129630423491884481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347714009987138830427284853610219655300888104218101308952755515491129630423491884481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (347714009987138830427284853610219655300888104218101308952755515491129630423491884481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P05AtanP3 * (q11EdgeS002G007082P05AtanDown ^ 2)) = q11EdgeS002G007082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05AtanDown ^ 2) 3 q11EdgeS002G007082P05AtanP3 q11EdgeS002G007082P05AtanP4 q11EdgeS002G007082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79e62f62098215e6 : q11EdgeS002G007082P05AtanP5 = N3.frac (267010129172477919146011331354851731934240072479949371218093148357638574102976215930554095842183864071601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanP5_exact : (q11EdgeS002G007082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G007082P05AtanP5 = N3.frac (267010129172477919146011331354851731934240072479949371218093148357638574102976215930554095842183864071601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_79e62f62098215e6
  have hBridge2 : q11EdgeS002G007082P05AtanP4 = N3.frac (347714009987138830427284853610219655300888104218101308952755515491129630423491884481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f7cfd525ff8cb30d
  have hBridge3 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge10 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (347714009987138830427284853610219655300888104218101308952755515491129630423491884481 : Int) * (767901555598389697521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (267010129172477919146011331354851731934240072479949371218093148357638574102976215930554095842183864071601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P05AtanP4 * (q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (267010129172477919146011331354851731934240072479949371218093148357638574102976215930554095842183864071601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267010129172477919146011331354851731934240072479949371218093148357638574102976215930554095842183864071601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (267010129172477919146011331354851731934240072479949371218093148357638574102976215930554095842183864071601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P05AtanP4 * (q11EdgeS002G007082P05AtanDown ^ 2)) = q11EdgeS002G007082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05AtanDown ^ 2) 4 q11EdgeS002G007082P05AtanP4 q11EdgeS002G007082P05AtanP5 q11EdgeS002G007082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8851ba6d4f64ccd2 : q11EdgeS002G007082P05AtanP6 = N3.frac (205037493552072767745948573470844116949814340388598721713919993339265259549788090628409943965373470769423085413427301876201121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanP6_exact : (q11EdgeS002G007082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G007082P05AtanP6 = N3.frac (205037493552072767745948573470844116949814340388598721713919993339265259549788090628409943965373470769423085413427301876201121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8851ba6d4f64ccd2
  have hBridge2 : q11EdgeS002G007082P05AtanP5 = N3.frac (267010129172477919146011331354851731934240072479949371218093148357638574102976215930554095842183864071601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_79e62f62098215e6
  have hBridge3 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27711036711 : Int) * (27711036711 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (767901555598389697521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P05AtanDown ^ 2) = (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanDown) := pow_two q11EdgeS002G007082P05AtanDown
  have hBridge10 : (q11EdgeS002G007082P05AtanDown ^ 2) = N3.frac (767901555598389697521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267010129172477919146011331354851731934240072479949371218093148357638574102976215930554095842183864071601 : Int) * (767901555598389697521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (205037493552072767745948573470844116949814340388598721713919993339265259549788090628409943965373470769423085413427301876201121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P05AtanP5 * (q11EdgeS002G007082P05AtanDown ^ 2)) = N3.frac (205037493552072767745948573470844116949814340388598721713919993339265259549788090628409943965373470769423085413427301876201121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205037493552072767745948573470844116949814340388598721713919993339265259549788090628409943965373470769423085413427301876201121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (205037493552072767745948573470844116949814340388598721713919993339265259549788090628409943965373470769423085413427301876201121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P05AtanP5 * (q11EdgeS002G007082P05AtanDown ^ 2)) = q11EdgeS002G007082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P05AtanDown ^ 2) 5 q11EdgeS002G007082P05AtanP5 q11EdgeS002G007082P05AtanP6 q11EdgeS002G007082P05AtanP5_exact hBridge19
def q11EdgeS002G007082P05AtanSeries : QI := ⟨((25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Rat) / (5005 * 2 ^ 494)), ((25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G007082P05AtanShifted : QI := ⟨((25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Rat) / (5005 * 2 ^ 494)), ((25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G007082P05AtanPositive : QI := ⟨((7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G007082P05AtanValue : QI := ⟨((1616637912479 : Rat) / 1099511627776), ((1616637912481 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f9bd4d55d895831d : q11EdgeS002G007082P05AtanSeries.lo = N3.frac (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36fa1587e692bbf0 : q11EdgeS002G007082P05AtanSeries.hi = N3.frac (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanSeries_exact : atser q11EdgeS002G007082P05AtanRatio = q11EdgeS002G007082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082P05AtanRatio q11EdgeS002G007082P05AtanDown q11EdgeS002G007082P05AtanUp q11EdgeS002G007082P05AtanH0 q11EdgeS002G007082P05AtanP6 q11EdgeS002G007082P05AtanSeries
    q11EdgeS002G007082P05AtanDown_exact q11EdgeS002G007082P05AtanUp_exact q11EdgeS002G007082P05AtanH0_exact q11EdgeS002G007082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P05AtanDown = N3.frac (27711036711) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G007082P05AtanUp = N3.frac (110844146845) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P05AtanH0 = N3.frac (944918306324915976967463220258456395921121307289734833786891864039665533200303564660827018571104227018656792260094157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_32c55967dd7ec8cc
  have hBridge7 : q11EdgeS002G007082P05AtanP6 = N3.frac (205037493552072767745948573470844116949814340388598721713919993339265259549788090628409943965373470769423085413427301876201121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8851ba6d4f64ccd2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (27711036711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27711036711 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27711036711 : Int) * (944918306324915976967463220258456395921121307289734833786891864039665533200303564660827018571104227018656792260094157 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (26184665875465690131735803749124364095562943206590153892524043594990392350675001396660339775244547998721276452228969844943597627 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanH0) = N3.frac (26184665875465690131735803749124364095562943206590153892524043594990392350675001396660339775244547998721276452228969844943597627) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27711036711 : Int) * (205037493552072767745948573470844116949814340388598721713919993339265259549788090628409943965373470769423085413427301876201121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5681801510952914257151357640968642012954682531142709183262109775141255085151121111674463016781917161316968536182372574621088441250353031 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanP6) = N3.frac (5681801510952914257151357640968642012954682531142709183262109775141255085151121111674463016781917161316968536182372574621088441250353031) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5681801510952914257151357640968642012954682531142709183262109775141255085151121111674463016781917161316968536182372574621088441250353031 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5681801510952914257151357640968642012954682531142709183262109775141255085151121111674463016781917161316968536182372574621088441250353031 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanP6) / (13 : Rat)) = N3.frac (5681801510952914257151357640968642012954682531142709183262109775141255085151121111674463016781917161316968536182372574621088441250353031) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((26184665875465690131735803749124364095562943206590153892524043594990392350675001396660339775244547998721276452228969844943597627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5681801510952914257151357640968642012954682531142709183262109775141255085151121111674463016781917161316968536182372574621088441250353031 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanH0) - ((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanP6) / (13 : Rat))) = N3.frac (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((26184665875465690131735803749124364095562943206590153892524043594990392350675001396660339775244547998721276452228969844943597627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5681801510952914257151357640968642012954682531142709183262109775141255085151121111674463016781917161316968536182372574621088441250353031 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25719946407053651452128205841432465014524403736597060623601455322599702004294202735574200277408324333391647091427028868766145282199259375788967713790471 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanH0) + ((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanP6) / (13 : Rat))) = N3.frac (25719946407053651452128205841432465014524403736597060623601455322599702004294202735574200277408324333391647091427028868766145282199259375788967713790471) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((110844146845 : Int) * 274877906944 - (27711036711 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G007082P05AtanUp - q11EdgeS002G007082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((25719946407053651452128205841432465014524403736597060623601455322599702004294202735574200277408324333391647091427028868766145282199259375788967713790471 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanH0) + ((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P05AtanUp - q11EdgeS002G007082P05AtanDown)) = N3.frac (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082P05AtanSeries.lo = N3.frac (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9bd4d55d895831d
  have hBridge52 : q11EdgeS002G007082P05AtanSeries.hi = N3.frac (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36fa1587e692bbf0
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanH0) - ((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanP6) / (13 : Rat))) = q11EdgeS002G007082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanH0) + ((q11EdgeS002G007082P05AtanDown * q11EdgeS002G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P05AtanUp - q11EdgeS002G007082P05AtanDown)) = q11EdgeS002G007082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bab013f980cba159 : q11EdgeS002G007082P05AtanShifted.lo = N3.frac (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_782b6a4f535dcd0f : q11EdgeS002G007082P05AtanShifted.hi = N3.frac (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanShifted_exact : atanS q11EdgeS002G007082P05AtanReduced = q11EdgeS002G007082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082P05AtanReduced q11EdgeS002G007082P05AtanRatio q11EdgeS002G007082P05AtanIndex q11EdgeS002G007082P05AtanSeries q11EdgeS002G007082P05AtanShifted
    q11EdgeS002G007082P05AtanIndex_exact q11EdgeS002G007082P05AtanRatio_exact q11EdgeS002G007082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P05AtanSeries.lo = N3.frac (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9bd4d55d895831d
  have hBridge5 : q11EdgeS002G007082P05AtanSeries.hi = N3.frac (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36fa1587e692bbf0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082P05AtanSeries.lo) = N3.frac (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082P05AtanSeries.hi) = N3.frac (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082P05AtanShifted.lo = N3.frac (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bab013f980cba159
  have hBridge17 : q11EdgeS002G007082P05AtanShifted.hi = N3.frac (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_782b6a4f535dcd0f
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082P05AtanSeries.lo) = q11EdgeS002G007082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082P05AtanSeries.hi) = q11EdgeS002G007082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d017a97f0e1e488b : q11EdgeS002G007082P05AtanPositive.lo = N3.frac (7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f7f871a78c80b39 : q11EdgeS002G007082P05AtanPositive.hi = N3.frac (7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P05AtanPositive_exact : atanP q11EdgeS002G007082P05AtanMagnitude = q11EdgeS002G007082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082P05AtanMagnitude q11EdgeS002G007082P05AtanReduced q11EdgeS002G007082P05AtanShifted q11EdgeS002G007082P05AtanPositive
    q11EdgeS002G007082P05AtanReduced_exact q11EdgeS002G007082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P05AtanMagnitude = N3.frac (954230390518860421237) (96198030887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96198030887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96198030887499999999 rfl
  have hInt7 : (1 : Int) * 96198030887500000000 < (954230390518860421237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 858032359631360421236 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082P05AtanShifted.lo = N3.frac (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bab013f980cba159
  have hBridge24 : q11EdgeS002G007082P05AtanShifted.hi = N3.frac (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_782b6a4f535dcd0f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (25719946407286472432294574640613224416667089349041219024256817043669068944895745112342683900208169850756279836747452319687064464314929179382645560400391 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P05AtanShifted.hi) = N3.frac (7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (25719946407049276464964772097454458469140857882247085518052475436528590179767343969158633914152334996868725015212814802993284855316801137689204941956601 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P05AtanShifted.lo) = N3.frac (7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082P05AtanPositive.lo = N3.frac (7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d017a97f0e1e488b
  have hBridge46 : q11EdgeS002G007082P05AtanPositive.hi = N3.frac (7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f7f871a78c80b39
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P05AtanShifted.hi) = q11EdgeS002G007082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P05AtanShifted.lo) = q11EdgeS002G007082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082P05AtanValue_exact : atanI q11EdgeS002G007082P05AtanArgument = q11EdgeS002G007082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082P05AtanArgument q11EdgeS002G007082P05AtanMagnitude q11EdgeS002G007082P05AtanPositive q11EdgeS002G007082P05AtanValue
    q11EdgeS002G007082P05AtanMagnitude_exact q11EdgeS002G007082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P05AtanArgument = N3.frac (954230390518860421237) (96198030887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96198030887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96198030887499999999 rfl
  have hInt7 : (0 : Int) * 96198030887500000000 ≤ (954230390518860421237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954230390518860421237 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P05AtanPositive.lo = N3.frac (7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d017a97f0e1e488b
  have hBridge10 : q11EdgeS002G007082P05AtanPositive.hi = N3.frac (7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f7f871a78c80b39
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1616637912479 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3766332959286318960346498545864331945510434621492655353896344025401652117735773282001318702704457781209068559551434775494395961342152197811461067565709442032894738432 rfl
  have hInt13 : (7179016558793119628519747366033023175441360628415197909570597829076077799982066530034829297015367868239056768483983093101532691821519591634360746443123427544529212757 : Int) * 1099511627776 < ((1616637912479 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1116276882692287639048780871359042229574482161019276086744306156762405867512016383218097561618285129933098249905640270628015638118734635925408410834290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G007082P05AtanPositive.lo) = N3.frac (1616637912479) 1099511627776 := root129_rdn_cert (1616637912479 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1616637912481 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3858083116926444466601221765853469547336128494228888387060358617905731285126123168558805240939000905907123786423736455157751624625304435970419482998469607343075098623 rfl
  have hInt17 : (7179016558797643782584111788212710785989725412548016850800566892494948468788213223160311184881209379543660983700224140663030032693262670296930824048807034992022153899 : Int) * 1099511627776 ≤ (1616637912481 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1024526725052162132794057651369904627748788288283043053580291564258326700121666496660611023383742005235043023033338590964659974835582397766449995401530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G007082P05AtanPositive.hi) = N3.frac (1616637912481) 1099511627776 := root129_rup_cert (1616637912481 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082P05AtanValue.lo = N3.frac (1616637912479) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G007082P05AtanValue.hi = N3.frac (1616637912481) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616637912479 : Int) * 1099511627776 = (1616637912479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082P05AtanPositive.lo) = q11EdgeS002G007082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616637912481 : Int) * 1099511627776 = (1616637912481 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082P05AtanPositive.hi) = q11EdgeS002G007082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082P05 : EV := ⟨⟨((-715371789333 : Rat) / 1099511627776), ((-715371789331 : Rat) / 1099511627776)⟩, ⟨((931730617175 : Rat) / 2199023255552), ((931730617177 : Rat) / 2199023255552)⟩, ⟨((1616637912479 : Rat) / 1099511627776), ((1616637912481 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G007082P05AtU_exact : edge q11EdgeS002G007082P05U q11EdgeS002G007082Y = q11EdgeS002G007082P05 := by
  refine q11Edge082_exact q11EdgeS002G007082P05U q11EdgeS002G007082Y q11EdgeS002G007082P05LogArgument q11EdgeS002G007082P05AtanArgument q11EdgeS002G007082P05LogValue q11EdgeS002G007082P05AtanValue q11EdgeS002G007082P05
    q11EdgeS002G007082P05LogArgument_exact q11EdgeS002G007082P05AtanArgument_exact q11EdgeS002G007082P05LogValue_exact q11EdgeS002G007082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P05U = N3.frac (954230390518860421237) (627823458331193502500) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (627823458331193502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627823458331193502499 rfl
  have hInt18 : (0 : Int) * 627823458331193502500 ≤ (954230390518860421237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954230390518860421237 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082P05LogValue.lo = N3.frac (931730617175) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G007082P05LogValue.hi = N3.frac (931730617177) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (931730617175 : Int) * (2199023255552 : Int) = (931730617175 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.lo) = N3.frac (931730617175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (931730617177 : Int) * (2199023255552 : Int) = (931730617177 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.hi) = N3.frac (931730617177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082P05AtanValue.lo = N3.frac (1616637912479) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G007082P05AtanValue.hi = N3.frac (1616637912481) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((931730617175 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1267292638377 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1267292638377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (954230390518860421237 : Int) * (-1267292638377 : Int) * (1380598385251376552901219450880000 : Int) = (-1209289149220161669208839332012349 : Int) * 627823458331193502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1209289149220161669208839332012349) (1380598385251376552901219450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (1616637912479 : Int) * (4314369953910551727816310784 : Int) = (971983648990989773094453125 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082P05AtanValue.lo) = N3.frac (971983648990989773094453125) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1209289149220161669208839332012349 : Int) * 4314369953910551727816310784 + (971983648990989773094453125 : Int) * 1380598385251376552901219450880000) * (1380598385251376552901219450880000 : Int) = (-898254381543044941818614332012349 : Int) * 1380598385251376552901219450880000 * 4314369953910551727816310784 := rfl
  have hBridge57 : ((q11EdgeS002G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P05AtanValue.lo)) = N3.frac (-898254381543044941818614332012349) (1380598385251376552901219450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((931730617177 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1267292638375 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1267292638375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11044787082011012423209755607040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (954230390518860421237 : Int) * (-1267292638375 : Int) * (11044787082011012423209755607040 : Int) = (-9674313193746025667422412889359 : Int) * 627823458331193502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.hi) - (1 : Rat))) = N3.frac (-9674313193746025667422412889359) (11044787082011012423209755607040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (1616637912481 : Int) * (4314369953910551727816310784 : Int) = (971983648992192248480546875 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082P05AtanValue.hi) = N3.frac (971983648992192248480546875) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11044787082011012423209755607040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11044787082011012423209755607040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9674313193746025667422412889359 : Int) * 4314369953910551727816310784 + (971983648992192248480546875 : Int) * 11044787082011012423209755607040) * (11044787082011012423209755607040 : Int) = (-7186035052326013511312212889359 : Int) * 11044787082011012423209755607040 * 4314369953910551727816310784 := rfl
  have hBridge77 : ((q11EdgeS002G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P05AtanValue.hi)) = N3.frac (-7186035052326013511312212889359) (11044787082011012423209755607040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1380598385251376552901219450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-715371789333 : Int) * 1380598385251376552901219450880000 ≤ (-898254381543044941818614332012349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210207059799033046068546739634176 rfl
  have hInt80 : (-898254381543044941818614332012349 : Int) * 1099511627776 < ((-715371789333 : Int)+1) * 1380598385251376552901219450880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170391325452343506832672711245823 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P05AtanValue.lo))) = N3.frac (-715371789333) 1099511627776 := root129_rdn_cert (-715371789333 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11044787082011012423209755607040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-715371789331 : Int)-1) * 11044787082011012423209755607040 < (-7186035052326013511312212889359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10808535268583531638862376861695 rfl
  have hInt84 : (-7186035052326013511312212889359 : Int) * 1099511627776 ≤ (-715371789331 : Int) * 11044787082011012423209755607040 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236251813427480784347378745344 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P05AtanValue.hi))) = N3.frac (-715371789331) 1099511627776 := root129_rup_cert (-715371789331 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082P05.g.lo = N3.frac (-715371789333) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-715371789333 : Int) * 1099511627776 = (-715371789333 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P05AtanValue.lo))) = q11EdgeS002G007082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082P05.g.hi = N3.frac (-715371789331) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-715371789331 : Int) * 1099511627776 = (-715371789331 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P05AtanValue.hi))) = q11EdgeS002G007082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082P05.l.lo = N3.frac (931730617175) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (931730617175 : Int) * 2199023255552 = (931730617175 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.lo) = q11EdgeS002G007082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082P05.l.hi = N3.frac (931730617177) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (931730617177 : Int) * 2199023255552 = (931730617177 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P05LogValue.hi) = q11EdgeS002G007082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082P05.a.lo = N3.frac (1616637912479) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1616637912479 : Int) * 1099511627776 = (1616637912479 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G007082P05AtanValue.lo = q11EdgeS002G007082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082P05.a.hi = N3.frac (1616637912481) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1616637912481 : Int) * 1099511627776 = (1616637912481 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G007082P05AtanValue.hi = q11EdgeS002G007082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082P05_exact : edge (q11EdgeS002G007082X - pinnedEdge 5) q11EdgeS002G007082Y = q11EdgeS002G007082P05 := by
  rw [q11EdgeS002G007082P05U_exact]
  exact q11EdgeS002G007082P05AtU_exact

end Li2Lean.P0.Q11Data
end
