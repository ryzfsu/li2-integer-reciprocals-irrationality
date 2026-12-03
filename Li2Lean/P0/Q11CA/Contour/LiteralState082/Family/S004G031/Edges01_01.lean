/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G031.Coordinates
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
def q11EdgeS004G031082P01U : Rat := ((4714328991583824814463 : Rat) / 3193394913206731122500)
def q11EdgeS004G031082P01LogArgument : Rat := ((31315478501756309277072710407648756373978369 : Rat) / 10197771071694625798943297442010110006250000)
def q11EdgeS004G031082P01AtanArgument : Rat := ((4714328991583824814463 : Rat) / 3015058981325000000000)
theorem q11EdgeS004G031082P01U_exact : q11EdgeS004G031082X - pinnedEdge 1 = q11EdgeS004G031082P01U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 32 - (12 : Int) * 6386789826413462245000) * (3193394913206731122500 : Int) = (4714328991583824814463 : Int) * 6386789826413462245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G031082X - pinnedEdge 1) = N3.frac (4714328991583824814463) (3193394913206731122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082P01U = N3.frac (4714328991583824814463) (3193394913206731122500) := rfl
  have hInt9 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4714328991583824814463 : Int) * 3193394913206731122500 = (4714328991583824814463 : Int) * 3193394913206731122500 := rfl
  have hBridge12 : (q11EdgeS004G031082X - pinnedEdge 1) = q11EdgeS004G031082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082P01LogArgument_exact : q11EdgeS004G031082P01U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082P01LogArgument := by
  have hBridge1 : q11EdgeS004G031082P01U = N3.frac (4714328991583824814463) (3193394913206731122500) := rfl
  have hInt2 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4714328991583824814463 : Int) * (4714328991583824814463 : Int) * (10197771071694625798943297442010110006250000 : Int) = (22224897840887762578317085407648756373978369 : Int) * 3193394913206731122500 * 3193394913206731122500 := rfl
  have hBridge6 : (q11EdgeS004G031082P01U * q11EdgeS004G031082P01U) = N3.frac (22224897840887762578317085407648756373978369) (10197771071694625798943297442010110006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01U ^ 2) = (q11EdgeS004G031082P01U * q11EdgeS004G031082P01U) := pow_two q11EdgeS004G031082P01U
  have hBridge8 : (q11EdgeS004G031082P01U ^ 2) = N3.frac (22224897840887762578317085407648756373978369) (10197771071694625798943297442010110006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt10 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206023592530000000 : Int) * (1206023592530000000 : Int) * (1631643371471140127830927590721617601 : Int) = (1454492905738967471800900000000000000 : Int) * 1277357965282692449 * 1277357965282692449 := rfl
  have hBridge14 : (q11EdgeS004G031082Y * q11EdgeS004G031082Y) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G031082Y ^ 2) = (q11EdgeS004G031082Y * q11EdgeS004G031082Y) := pow_two q11EdgeS004G031082Y
  have hBridge16 : (q11EdgeS004G031082Y ^ 2) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := hBridge15.trans hBridge14
  have hInt17 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22224897840887762578317085407648756373978369 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 10197771071694625798943297442010110006250000) * (10197771071694625798943297442010110006250000 : Int) = (31315478501756309277072710407648756373978369 : Int) * 10197771071694625798943297442010110006250000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082P01U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (31315478501756309277072710407648756373978369) (10197771071694625798943297442010110006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082P01LogArgument = N3.frac (31315478501756309277072710407648756373978369) (10197771071694625798943297442010110006250000) := rfl
  have hInt23 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31315478501756309277072710407648756373978369 : Int) * 10197771071694625798943297442010110006250000 = (31315478501756309277072710407648756373978369 : Int) * 10197771071694625798943297442010110006250000 := rfl
  have hBridge26 : ((q11EdgeS004G031082P01U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082P01AtanArgument_exact : q11EdgeS004G031082P01U / q11EdgeS004G031082Y = q11EdgeS004G031082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G031082P01U = N3.frac (4714328991583824814463) (3193394913206731122500) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4714328991583824814463 : Int) * 1277357965282692449 * (3015058981325000000000 : Int) = (4714328991583824814463 : Int) * 3193394913206731122500 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082P01U / q11EdgeS004G031082Y) = N3.frac (4714328991583824814463) (3015058981325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082P01AtanArgument = N3.frac (4714328991583824814463) (3015058981325000000000) := rfl
  have hInt10 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4714328991583824814463 : Int) * 3015058981325000000000 = (4714328991583824814463 : Int) * 3015058981325000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082P01U / q11EdgeS004G031082Y) = q11EdgeS004G031082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082P01LogK : Int := 2
def q11EdgeS004G031082P01LogDown : Rat := ((844099472815 : Rat) / 1099511627776)
def q11EdgeS004G031082P01LogUp : Rat := ((52756217051 : Rat) / 68719476736)
def q11EdgeS004G031082P01LogY : Rat := ((-255412154961 : Rat) / 1943611100591)
theorem q11EdgeS004G031082P01LogK_exact : logRed q11EdgeS004G031082P01LogArgument = q11EdgeS004G031082P01LogK := by
  have hBridge1 : q11EdgeS004G031082P01LogArgument = N3.frac (31315478501756309277072710407648756373978369) (10197771071694625798943297442010110006250000) := rfl
  have hInt2 : (10197771071694625798943297442010110006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3991898500183985533564704140335256286851729 : Int) * 31315478501756309277072710407648756373978369 + (-12258385757519410232413741019425463228035161 : Int) * 10197771071694625798943297442010110006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082P01LogArgument.num = (31315478501756309277072710407648756373978369 : Int) ∧ q11EdgeS004G031082P01LogArgument.den = (10197771071694625798943297442010110006250000 : Nat) := N3.canonical hInt2 (3991898500183985533564704140335256286851729) (-12258385757519410232413741019425463228035161) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 31315478501756309277072710407648756373978369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (31315478501756309277072710407648756373978369 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 31315478501756309277072710407648756373978369 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 10197771071694625798943297442010110006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10197771071694625798943297442010110006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10197771071694625798943297442010110006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31315478501756309277072710407648756373978369 : Int) * 1 * (40791084286778503195773189768040440025000000 : Int) = (31315478501756309277072710407648756373978369 : Int) * 10197771071694625798943297442010110006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082P01LogArgument / pow2z (2 : Int)) = N3.frac (31315478501756309277072710407648756373978369) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (31315478501756309277072710407648756373978369 : Int) * 3 ≤ (4 : Int) * 40791084286778503195773189768040440025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69217901641845084951874627849215490978064893 rfl
  have hBridge42 : (q11EdgeS004G031082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt45 : (2 : Int) * 40791084286778503195773189768040440025000000 ≤ (31315478501756309277072710407648756373978369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12364266931711921439671751686865389071935107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G031082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31315478501756309277072710407648756373978369 : Int) - (Nat.log2 10197771071694625798943297442010110006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G031082P01LogDown_exact : rdn (q11EdgeS004G031082P01LogArgument / pow2z q11EdgeS004G031082P01LogK) = q11EdgeS004G031082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P01LogArgument = N3.frac (31315478501756309277072710407648756373978369) (10197771071694625798943297442010110006250000) := rfl
  have hInt10 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31315478501756309277072710407648756373978369 : Int) * 1 * (40791084286778503195773189768040440025000000 : Int) = (31315478501756309277072710407648756373978369 : Int) * 10197771071694625798943297442010110006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P01LogArgument / pow2z q11EdgeS004G031082P01LogK) = N3.frac (31315478501756309277072710407648756373978369) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40791084286778503195773189768040440025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (844099472815 : Int) * 40791084286778503195773189768040440025000000 ≤ (31315478501756309277072710407648756373978369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28448465885363397108253080911886487828577344 rfl
  have hInt18 : (31315478501756309277072710407648756373978369 : Int) * 1099511627776 < ((844099472815 : Int)+1) * 40791084286778503195773189768040440025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12342618401415106087520108856153952196422655 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082P01LogArgument / pow2z q11EdgeS004G031082P01LogK)) = N3.frac (844099472815) 1099511627776 := root129_rdn_cert (844099472815 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P01LogDown = N3.frac (844099472815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (844099472815 : Int) * 1099511627776 = (844099472815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082P01LogArgument / pow2z q11EdgeS004G031082P01LogK)) = q11EdgeS004G031082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P01LogUp_exact : rup (q11EdgeS004G031082P01LogArgument / pow2z q11EdgeS004G031082P01LogK) = q11EdgeS004G031082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P01LogArgument = N3.frac (31315478501756309277072710407648756373978369) (10197771071694625798943297442010110006250000) := rfl
  have hInt10 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31315478501756309277072710407648756373978369 : Int) * 1 * (40791084286778503195773189768040440025000000 : Int) = (31315478501756309277072710407648756373978369 : Int) * 10197771071694625798943297442010110006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P01LogArgument / pow2z q11EdgeS004G031082P01LogK) = N3.frac (31315478501756309277072710407648756373978369) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40791084286778503195773189768040440025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((844099472816 : Int)-1) * 40791084286778503195773189768040440025000000 < (31315478501756309277072710407648756373978369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28448465885363397108253080911886487828577343 rfl
  have hInt18 : (31315478501756309277072710407648756373978369 : Int) * 1099511627776 ≤ (844099472816 : Int) * 40791084286778503195773189768040440025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12342618401415106087520108856153952196422656 rfl
  have hBridge19 : (rup (q11EdgeS004G031082P01LogArgument / pow2z q11EdgeS004G031082P01LogK)) = N3.frac (844099472816) 1099511627776 := root129_rup_cert (844099472816 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P01LogUp = N3.frac (52756217051) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (844099472816 : Int) * 68719476736 = (52756217051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082P01LogArgument / pow2z q11EdgeS004G031082P01LogK)) = q11EdgeS004G031082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P01LogY_exact : logCoordinate q11EdgeS004G031082P01LogDown = q11EdgeS004G031082P01LogY := by
  have hBridge1 : q11EdgeS004G031082P01LogDown = N3.frac (844099472815) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((844099472815 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255412154961 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082P01LogDown - (1 : Rat)) = N3.frac (-255412154961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((844099472815 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1943611100591 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082P01LogDown + (1 : Rat)) = N3.frac (1943611100591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-255412154961 : Int) * 1099511627776 * (1943611100591 : Int) = (-255412154961 : Int) * 1099511627776 * (1943611100591 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082P01LogDown - (1 : Rat)) / (q11EdgeS004G031082P01LogDown + (1 : Rat))) = N3.frac (-255412154961) (1943611100591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082P01LogDown = ((q11EdgeS004G031082P01LogDown - (1 : Rat)) / (q11EdgeS004G031082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082P01LogDown = N3.frac (-255412154961) (1943611100591) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt23 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-255412154961 : Int) * 1943611100591 = (-255412154961 : Int) * 1943611100591 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082P01LogDown = q11EdgeS004G031082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082P01LogH0 : Rat := ((297901899893875713966663288244854237123409481522255640685971507690803107705995831681069606354304364992644655915995206686802572 : Rat) / 296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385)
def q11EdgeS004G031082P01LogH1 : Rat := ((79226066494761165409900757137960595797298577819108066392987621896542995430221865796666103020127358241 : Rat) / 235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755)
def q11EdgeS004G031082P01LogH2 : Rat := ((4202843717392753962325999969861731564330290110393243229516963584217896073312 : Rat) / 20754723610303966809752006108093184946728408645455026175866379817319472690785)
def q11EdgeS004G031082P01LogH3 : Rat := ((159113058470069227547077451031573508213985005944311 : Rat) / 1098824181765024695384413599376337845866691320505997)
def q11EdgeS004G031082P01LogH4 : Rat := ((42140983533862538418245780 : Rat) / 373984786923715273734378819)
def q11EdgeS004G031082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P01LogP1 : Rat := ((65235368901821876911521 : Rat) / 3777624110340558320549281)
def q11EdgeS004G031082P01LogP2 : Rat := ((4255653355756788834830249425674533297662533441 : Rat) / 14270443919026294745252124667225166829437549616961)
def q11EdgeS004G031082P01LogP3 : Rat := ((277619116581070334911842648070920422024302879498709876694005460673761 : Rat) / 53908373013776537168187028852190090770723139338844223833419168356673955041)
def q11EdgeS004G031082P01LogP4 : Rat := ((18110585484364017913516512988241028078773661736479988717111135224522534792099920514443300481 : Rat) / 203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521)
def q11EdgeS004G031082P01LogP5 : Rat := ((1181450725100467148022548191822724611997508129809580650570240784291463245533894429009283756028465990652994053741601 : Rat) / 769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401)
def q11EdgeS004G031082P01LogP6 : Rat := ((77072373891253921761742121891657046708953177312526413668337220474576002130753124360134665828341279478621475069350028972271225924073885121 : Rat) / 2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681)
theorem q11EdgeS004G031082P01LogH6_exact : hsum (q11EdgeS004G031082P01LogY ^ 2) 6 0 = q11EdgeS004G031082P01LogH6 := by
  have hBridge1 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt2 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge6 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge8 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082P01LogH5_exact : hsum (q11EdgeS004G031082P01LogY ^ 2) 5 1 = q11EdgeS004G031082P01LogH5 := by
  have hBridge1 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt2 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge6 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge8 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65235368901821876911521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3777624110340558320549281 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH6)) = q11EdgeS004G031082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 5 0 q11EdgeS004G031082P01LogH6 q11EdgeS004G031082P01LogH5 q11EdgeS004G031082P01LogH6_exact hBridge32
theorem q11EdgeS004G031082P01LogH4_exact : hsum (q11EdgeS004G031082P01LogY ^ 2) 4 2 = q11EdgeS004G031082P01LogH4 := by
  have hBridge1 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt2 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge6 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge8 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P01LogH4 = N3.frac (42140983533862538418245780) (373984786923715273734378819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41553865213746141526042091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65235368901821876911521 : Int) * (1 : Int) * (41553865213746141526042091 : Int) = (65235368901821876911521 : Int) * 3777624110340558320549281 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH5) = N3.frac (65235368901821876911521) (41553865213746141526042091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41553865213746141526042091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (373984786923715273734378819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41553865213746141526042091 + (65235368901821876911521 : Int) * 9) * (373984786923715273734378819 : Int) = (42140983533862538418245780 : Int) * 9 * 41553865213746141526042091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH5)) = N3.frac (42140983533862538418245780) (373984786923715273734378819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (373984786923715273734378819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (373984786923715273734378819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42140983533862538418245780 : Int) * 373984786923715273734378819 = (42140983533862538418245780 : Int) * 373984786923715273734378819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH5)) = q11EdgeS004G031082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 4 1 q11EdgeS004G031082P01LogH5 q11EdgeS004G031082P01LogH4 q11EdgeS004G031082P01LogH5_exact hBridge32
theorem q11EdgeS004G031082P01LogH3_exact : hsum (q11EdgeS004G031082P01LogY ^ 2) 3 3 = q11EdgeS004G031082P01LogH3 := by
  have hBridge1 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt2 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge6 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge8 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P01LogH3 = N3.frac (159113058470069227547077451031573508213985005944311) (1098824181765024695384413599376337845866691320505997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P01LogH4 = N3.frac (42140983533862538418245780) (373984786923715273734378819) := rfl
  have hInt19 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (373984786923715273734378819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156974883109289242197773371339476835123813045786571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65235368901821876911521 : Int) * (42140983533862538418245780 : Int) * (156974883109289242197773371339476835123813045786571 : Int) = (305453622968569335614868527442381870024565736820 : Int) * 3777624110340558320549281 * 373984786923715273734378819 := rfl
  have hBridge23 : ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH4) = N3.frac (305453622968569335614868527442381870024565736820) (156974883109289242197773371339476835123813045786571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156974883109289242197773371339476835123813045786571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1098824181765024695384413599376337845866691320505997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156974883109289242197773371339476835123813045786571 + (305453622968569335614868527442381870024565736820 : Int) * 7) * (1098824181765024695384413599376337845866691320505997 : Int) = (159113058470069227547077451031573508213985005944311 : Int) * 7 * 156974883109289242197773371339476835123813045786571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH4)) = N3.frac (159113058470069227547077451031573508213985005944311) (1098824181765024695384413599376337845866691320505997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1098824181765024695384413599376337845866691320505997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1098824181765024695384413599376337845866691320505997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159113058470069227547077451031573508213985005944311 : Int) * 1098824181765024695384413599376337845866691320505997 = (159113058470069227547077451031573508213985005944311 : Int) * 1098824181765024695384413599376337845866691320505997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH4)) = q11EdgeS004G031082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 3 2 q11EdgeS004G031082P01LogH4 q11EdgeS004G031082P01LogH3 q11EdgeS004G031082P01LogH4_exact hBridge32
theorem q11EdgeS004G031082P01LogH2_exact : hsum (q11EdgeS004G031082P01LogY ^ 2) 2 4 = q11EdgeS004G031082P01LogH2 := by
  have hBridge1 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt2 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge6 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge8 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P01LogH2 = N3.frac (4202843717392753962325999969861731564330290110393243229516963584217896073312) (20754723610303966809752006108093184946728408645455026175866379817319472690785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P01LogH3 = N3.frac (159113058470069227547077451031573508213985005944311) (1098824181765024695384413599376337845866691320505997) := rfl
  have hInt19 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1098824181765024695384413599376337845866691320505997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4150944722060793361950401221618636989345681729091005235173275963463894538157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65235368901821876911521 : Int) * (159113058470069227547077451031573508213985005944311 : Int) * (4150944722060793361950401221618636989345681729091005235173275963463894538157 : Int) = (10379799066392120075119749648618914996921676260447598868737524150800307031 : Int) * 3777624110340558320549281 * 1098824181765024695384413599376337845866691320505997 := rfl
  have hBridge23 : ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH3) = N3.frac (10379799066392120075119749648618914996921676260447598868737524150800307031) (4150944722060793361950401221618636989345681729091005235173275963463894538157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4150944722060793361950401221618636989345681729091005235173275963463894538157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20754723610303966809752006108093184946728408645455026175866379817319472690785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4150944722060793361950401221618636989345681729091005235173275963463894538157 + (10379799066392120075119749648618914996921676260447598868737524150800307031 : Int) * 5) * (20754723610303966809752006108093184946728408645455026175866379817319472690785 : Int) = (4202843717392753962325999969861731564330290110393243229516963584217896073312 : Int) * 5 * 4150944722060793361950401221618636989345681729091005235173275963463894538157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH3)) = N3.frac (4202843717392753962325999969861731564330290110393243229516963584217896073312) (20754723610303966809752006108093184946728408645455026175866379817319472690785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20754723610303966809752006108093184946728408645455026175866379817319472690785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20754723610303966809752006108093184946728408645455026175866379817319472690785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4202843717392753962325999969861731564330290110393243229516963584217896073312 : Int) * 20754723610303966809752006108093184946728408645455026175866379817319472690785 = (4202843717392753962325999969861731564330290110393243229516963584217896073312 : Int) * 20754723610303966809752006108093184946728408645455026175866379817319472690785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH3)) = q11EdgeS004G031082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 2 3 q11EdgeS004G031082P01LogH3 q11EdgeS004G031082P01LogH2 q11EdgeS004G031082P01LogH3_exact hBridge32
theorem q11EdgeS004G031082P01LogH1_exact : hsum (q11EdgeS004G031082P01LogY ^ 2) 1 5 = q11EdgeS004G031082P01LogH1 := by
  have hBridge1 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt2 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge6 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge8 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P01LogH1 = N3.frac (79226066494761165409900757137960595797298577819108066392987621896542995430221865796666103020127358241) (235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P01LogH2 = N3.frac (4202843717392753962325999969861731564330290110393243229516963584217896073312) (20754723610303966809752006108093184946728408645455026175866379817319472690785) := rfl
  have hInt19 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20754723610303966809752006108093184946728408645455026175866379817319472690785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78403544313738703265348590360256357591479647256969997867927502915516696697170278321646676360267075585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65235368901821876911521 : Int) * (4202843717392753962325999969861731564330290110393243229516963584217896073312 : Int) * (78403544313738703265348590360256357591479647256969997867927502915516696697170278321646676360267075585 : Int) = (274174060340820714850722259234746068606310187379356175020039660342099577683862491673142219953427552 : Int) * 3777624110340558320549281 * 20754723610303966809752006108093184946728408645455026175866379817319472690785 := rfl
  have hBridge23 : ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH2) = N3.frac (274174060340820714850722259234746068606310187379356175020039660342099577683862491673142219953427552) (78403544313738703265348590360256357591479647256969997867927502915516696697170278321646676360267075585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78403544313738703265348590360256357591479647256969997867927502915516696697170278321646676360267075585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78403544313738703265348590360256357591479647256969997867927502915516696697170278321646676360267075585 + (274174060340820714850722259234746068606310187379356175020039660342099577683862491673142219953427552 : Int) * 3) * (235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755 : Int) = (79226066494761165409900757137960595797298577819108066392987621896542995430221865796666103020127358241 : Int) * 3 * 78403544313738703265348590360256357591479647256969997867927502915516696697170278321646676360267075585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH2)) = N3.frac (79226066494761165409900757137960595797298577819108066392987621896542995430221865796666103020127358241) (235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79226066494761165409900757137960595797298577819108066392987621896542995430221865796666103020127358241 : Int) * 235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755 = (79226066494761165409900757137960595797298577819108066392987621896542995430221865796666103020127358241 : Int) * 235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH2)) = q11EdgeS004G031082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 1 4 q11EdgeS004G031082P01LogH2 q11EdgeS004G031082P01LogH1 q11EdgeS004G031082P01LogH2_exact hBridge32
theorem q11EdgeS004G031082P01LogH0_exact : hsum (q11EdgeS004G031082P01LogY ^ 2) 0 6 = q11EdgeS004G031082P01LogH0 := by
  have hBridge1 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt2 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge6 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge8 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P01LogH0 = N3.frac (297901899893875713966663288244854237123409481522255640685971507690803107705995831681069606354304364992644655915995206686802572) (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P01LogH1 = N3.frac (79226066494761165409900757137960595797298577819108066392987621896542995430221865796666103020127358241) (235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755) := rfl
  have hInt19 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65235368901821876911521 : Int) * (79226066494761165409900757137960595797298577819108066392987621896542995430221865796666103020127358241 : Int) * (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 : Int) = (1722780558142004894748742818215896089303396497684883855208134055791231481611464629731001416721614841927623515610729942398187 : Int) * 3777624110340558320549281 * 235210632941216109796045771080769072774438941770909993603782508746550090091510834964940029080801226755 := rfl
  have hBridge23 : ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH1) = N3.frac (1722780558142004894748742818215896089303396497684883855208134055791231481611464629731001416721614841927623515610729942398187) (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 + (1722780558142004894748742818215896089303396497684883855208134055791231481611464629731001416721614841927623515610729942398187 : Int) * 1) * (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 : Int) = (297901899893875713966663288244854237123409481522255640685971507690803107705995831681069606354304364992644655915995206686802572 : Int) * 1 * 296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH1)) = N3.frac (297901899893875713966663288244854237123409481522255640685971507690803107705995831681069606354304364992644655915995206686802572) (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297901899893875713966663288244854237123409481522255640685971507690803107705995831681069606354304364992644655915995206686802572 : Int) * 296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 = (297901899893875713966663288244854237123409481522255640685971507690803107705995831681069606354304364992644655915995206686802572 : Int) * 296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P01LogY ^ 2) * q11EdgeS004G031082P01LogH1)) = q11EdgeS004G031082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 0 5 q11EdgeS004G031082P01LogH1 q11EdgeS004G031082P01LogH0 q11EdgeS004G031082P01LogH1_exact hBridge32
theorem q11EdgeS004G031082P01LogP0_exact : (q11EdgeS004G031082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P01LogP0 := by
  have hBridge1 : q11EdgeS004G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082P01LogP1_exact : (q11EdgeS004G031082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P01LogP1 := by
  have hBridge1 : q11EdgeS004G031082P01LogP1 = N3.frac (65235368901821876911521) (3777624110340558320549281) := rfl
  have hBridge2 : q11EdgeS004G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt4 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge8 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge10 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (65235368901821876911521 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1 * 3777624110340558320549281 := rfl
  have hBridge15 : (q11EdgeS004G031082P01LogP0 * (q11EdgeS004G031082P01LogY ^ 2)) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65235368901821876911521 : Int) * 3777624110340558320549281 = (65235368901821876911521 : Int) * 3777624110340558320549281 := rfl
  have hBridge19 : (q11EdgeS004G031082P01LogP0 * (q11EdgeS004G031082P01LogY ^ 2)) = q11EdgeS004G031082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 0 q11EdgeS004G031082P01LogP0 q11EdgeS004G031082P01LogP1 q11EdgeS004G031082P01LogP0_exact hBridge19
theorem q11EdgeS004G031082P01LogP2_exact : (q11EdgeS004G031082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P01LogP2 := by
  have hBridge1 : q11EdgeS004G031082P01LogP2 = N3.frac (4255653355756788834830249425674533297662533441) (14270443919026294745252124667225166829437549616961) := rfl
  have hBridge2 : q11EdgeS004G031082P01LogP1 = N3.frac (65235368901821876911521) (3777624110340558320549281) := rfl
  have hBridge3 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt4 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge8 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge10 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge9.trans hBridge8
  have hInt11 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14270443919026294745252124667225166829437549616961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65235368901821876911521 : Int) * (65235368901821876911521 : Int) * (14270443919026294745252124667225166829437549616961 : Int) = (4255653355756788834830249425674533297662533441 : Int) * 3777624110340558320549281 * 3777624110340558320549281 := rfl
  have hBridge15 : (q11EdgeS004G031082P01LogP1 * (q11EdgeS004G031082P01LogY ^ 2)) = N3.frac (4255653355756788834830249425674533297662533441) (14270443919026294745252124667225166829437549616961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14270443919026294745252124667225166829437549616961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14270443919026294745252124667225166829437549616961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4255653355756788834830249425674533297662533441 : Int) * 14270443919026294745252124667225166829437549616961 = (4255653355756788834830249425674533297662533441 : Int) * 14270443919026294745252124667225166829437549616961 := rfl
  have hBridge19 : (q11EdgeS004G031082P01LogP1 * (q11EdgeS004G031082P01LogY ^ 2)) = q11EdgeS004G031082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 1 q11EdgeS004G031082P01LogP1 q11EdgeS004G031082P01LogP2 q11EdgeS004G031082P01LogP1_exact hBridge19
theorem q11EdgeS004G031082P01LogP3_exact : (q11EdgeS004G031082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P01LogP3 := by
  have hBridge1 : q11EdgeS004G031082P01LogP3 = N3.frac (277619116581070334911842648070920422024302879498709876694005460673761) (53908373013776537168187028852190090770723139338844223833419168356673955041) := rfl
  have hBridge2 : q11EdgeS004G031082P01LogP2 = N3.frac (4255653355756788834830249425674533297662533441) (14270443919026294745252124667225166829437549616961) := rfl
  have hBridge3 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt4 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge8 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge10 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge9.trans hBridge8
  have hInt11 : (14270443919026294745252124667225166829437549616961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53908373013776537168187028852190090770723139338844223833419168356673955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4255653355756788834830249425674533297662533441 : Int) * (65235368901821876911521 : Int) * (53908373013776537168187028852190090770723139338844223833419168356673955041 : Int) = (277619116581070334911842648070920422024302879498709876694005460673761 : Int) * 14270443919026294745252124667225166829437549616961 * 3777624110340558320549281 := rfl
  have hBridge15 : (q11EdgeS004G031082P01LogP2 * (q11EdgeS004G031082P01LogY ^ 2)) = N3.frac (277619116581070334911842648070920422024302879498709876694005460673761) (53908373013776537168187028852190090770723139338844223833419168356673955041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53908373013776537168187028852190090770723139338844223833419168356673955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53908373013776537168187028852190090770723139338844223833419168356673955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277619116581070334911842648070920422024302879498709876694005460673761 : Int) * 53908373013776537168187028852190090770723139338844223833419168356673955041 = (277619116581070334911842648070920422024302879498709876694005460673761 : Int) * 53908373013776537168187028852190090770723139338844223833419168356673955041 := rfl
  have hBridge19 : (q11EdgeS004G031082P01LogP2 * (q11EdgeS004G031082P01LogY ^ 2)) = q11EdgeS004G031082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 2 q11EdgeS004G031082P01LogP2 q11EdgeS004G031082P01LogP3 q11EdgeS004G031082P01LogP2_exact hBridge19
theorem q11EdgeS004G031082P01LogP4_exact : (q11EdgeS004G031082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P01LogP4 := by
  have hBridge1 : q11EdgeS004G031082P01LogP4 = N3.frac (18110585484364017913516512988241028078773661736479988717111135224522534792099920514443300481) (203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521) := rfl
  have hBridge2 : q11EdgeS004G031082P01LogP3 = N3.frac (277619116581070334911842648070920422024302879498709876694005460673761) (53908373013776537168187028852190090770723139338844223833419168356673955041) := rfl
  have hBridge3 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt4 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge8 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge10 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge9.trans hBridge8
  have hInt11 : (53908373013776537168187028852190090770723139338844223833419168356673955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (277619116581070334911842648070920422024302879498709876694005460673761 : Int) * (65235368901821876911521 : Int) * (203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521 : Int) = (18110585484364017913516512988241028078773661736479988717111135224522534792099920514443300481 : Int) * 53908373013776537168187028852190090770723139338844223833419168356673955041 * 3777624110340558320549281 := rfl
  have hBridge15 : (q11EdgeS004G031082P01LogP3 * (q11EdgeS004G031082P01LogY ^ 2)) = N3.frac (18110585484364017913516512988241028078773661736479988717111135224522534792099920514443300481) (203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18110585484364017913516512988241028078773661736479988717111135224522534792099920514443300481 : Int) * 203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521 = (18110585484364017913516512988241028078773661736479988717111135224522534792099920514443300481 : Int) * 203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521 := rfl
  have hBridge19 : (q11EdgeS004G031082P01LogP3 * (q11EdgeS004G031082P01LogY ^ 2)) = q11EdgeS004G031082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 3 q11EdgeS004G031082P01LogP3 q11EdgeS004G031082P01LogP4 q11EdgeS004G031082P01LogP3_exact hBridge19
theorem q11EdgeS004G031082P01LogP5_exact : (q11EdgeS004G031082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P01LogP5 := by
  have hBridge1 : q11EdgeS004G031082P01LogP5 = N3.frac (1181450725100467148022548191822724611997508129809580650570240784291463245533894429009283756028465990652994053741601) (769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401) := rfl
  have hBridge2 : q11EdgeS004G031082P01LogP4 = N3.frac (18110585484364017913516512988241028078773661736479988717111135224522534792099920514443300481) (203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521) := rfl
  have hBridge3 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt4 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge8 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge10 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge9.trans hBridge8
  have hInt11 : (203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18110585484364017913516512988241028078773661736479988717111135224522534792099920514443300481 : Int) * (65235368901821876911521 : Int) * (769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401 : Int) = (1181450725100467148022548191822724611997508129809580650570240784291463245533894429009283756028465990652994053741601 : Int) * 203645569646074553935970364572094435302544538329792202254357150429913497914727995640640717818875521 * 3777624110340558320549281 := rfl
  have hBridge15 : (q11EdgeS004G031082P01LogP4 * (q11EdgeS004G031082P01LogY ^ 2)) = N3.frac (1181450725100467148022548191822724611997508129809580650570240784291463245533894429009283756028465990652994053741601) (769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1181450725100467148022548191822724611997508129809580650570240784291463245533894429009283756028465990652994053741601 : Int) * 769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401 = (1181450725100467148022548191822724611997508129809580650570240784291463245533894429009283756028465990652994053741601 : Int) * 769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401 := rfl
  have hBridge19 : (q11EdgeS004G031082P01LogP4 * (q11EdgeS004G031082P01LogY ^ 2)) = q11EdgeS004G031082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 4 q11EdgeS004G031082P01LogP4 q11EdgeS004G031082P01LogP5 q11EdgeS004G031082P01LogP4_exact hBridge19
theorem q11EdgeS004G031082P01LogP6_exact : (q11EdgeS004G031082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P01LogP6 := by
  have hBridge1 : q11EdgeS004G031082P01LogP6 = N3.frac (77072373891253921761742121891657046708953177312526413668337220474576002130753124360134665828341279478621475069350028972271225924073885121) (2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681) := rfl
  have hBridge2 : q11EdgeS004G031082P01LogP5 = N3.frac (1181450725100467148022548191822724611997508129809580650570240784291463245533894429009283756028465990652994053741601) (769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401) := rfl
  have hBridge3 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hInt4 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge8 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge10 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge9.trans hBridge8
  have hInt11 : (769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1181450725100467148022548191822724611997508129809580650570240784291463245533894429009283756028465990652994053741601 : Int) * (65235368901821876911521 : Int) * (2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681 : Int) = (77072373891253921761742121891657046708953177312526413668337220474576002130753124360134665828341279478621475069350028972271225924073885121 : Int) * 769296413859048594991985832276982703984691129933950017742242528922108769413985368964515856980734415975888395845154485050401 * 3777624110340558320549281 := rfl
  have hBridge15 : (q11EdgeS004G031082P01LogP5 * (q11EdgeS004G031082P01LogY ^ 2)) = N3.frac (77072373891253921761742121891657046708953177312526413668337220474576002130753124360134665828341279478621475069350028972271225924073885121) (2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77072373891253921761742121891657046708953177312526413668337220474576002130753124360134665828341279478621475069350028972271225924073885121 : Int) * 2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681 = (77072373891253921761742121891657046708953177312526413668337220474576002130753124360134665828341279478621475069350028972271225924073885121 : Int) * 2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681 := rfl
  have hBridge19 : (q11EdgeS004G031082P01LogP5 * (q11EdgeS004G031082P01LogY ^ 2)) = q11EdgeS004G031082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01LogY ^ 2) 5 q11EdgeS004G031082P01LogP5 q11EdgeS004G031082P01LogP6 q11EdgeS004G031082P01LogP5_exact hBridge19
def q11EdgeS004G031082P01LogPositive : QI := ⟨((1233589728353 : Rat) / 1099511627776), ((616794864185 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082P01LogPositive_exact : logPos q11EdgeS004G031082P01LogArgument q11EdgeS004G031082P01LogK = q11EdgeS004G031082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082P01LogArgument q11EdgeS004G031082P01LogK q11EdgeS004G031082P01LogDown q11EdgeS004G031082P01LogUp q11EdgeS004G031082P01LogY q11EdgeS004G031082P01LogH0 q11EdgeS004G031082P01LogP6 q11EdgeS004G031082P01LogPositive
    q11EdgeS004G031082P01LogDown_exact q11EdgeS004G031082P01LogUp_exact q11EdgeS004G031082P01LogY_exact q11EdgeS004G031082P01LogH0_exact q11EdgeS004G031082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P01LogDown = N3.frac (844099472815) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082P01LogUp = N3.frac (52756217051) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G031082P01LogY = N3.frac (-255412154961) (1943611100591) := rfl
  have hBridge7 : q11EdgeS004G031082P01LogH0 = N3.frac (297901899893875713966663288244854237123409481522255640685971507690803107705995831681069606354304364992644655915995206686802572) (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385) := rfl
  have hBridge8 : q11EdgeS004G031082P01LogP6 = N3.frac (77072373891253921761742121891657046708953177312526413668337220474576002130753124360134665828341279478621475069350028972271225924073885121) (2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (844099472815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844099472814 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1943611100591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1943611100590 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-255412154961 : Int) * 1 < (0 : Int) * 1943611100591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255412154960 rfl
  have hBridge16 : q11EdgeS004G031082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082P01LogY) = N3.frac (255412154961) (1943611100591) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-255412154961) (1943611100591))
  have hInt18 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-255412154961 : Int) * (297901899893875713966663288244854237123409481522255640685971507690803107705995831681069606354304364992644655915995206686802572 : Int) * (575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 : Int) = (-76087766218870893310527915765304520123021701375219023869141691061154206619944180590145423428392856740860060482024693128822841913277359692 : Int) * 1943611100591 * 296179119335733709071914545426638341034106085024570756830763373635011876224384367051338604937582750150717032400384476744404385 := rfl
  have hBridge22 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0) = N3.frac (-76087766218870893310527915765304520123021701375219023869141691061154206619944180590145423428392856740860060482024693128822841913277359692) (575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-76087766218870893310527915765304520123021701375219023869141691061154206619944180590145423428392856740860060482024693128822841913277359692 : Int) * (575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 : Int) = (-152175532437741786621055831530609040246043402750438047738283382122308413239888361180290846856785713481720120964049386257645683826554719384 : Int) * 1 * 575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) = N3.frac (-152175532437741786621055831530609040246043402750438047738283382122308413239888361180290846856785713481720120964049386257645683826554719384) (575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5648352866345237097454650110016953971700058776414391538256011803433169063200156094696666464952874761207049873258947653124152608217746804034004377822821242303471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255412154961 : Int) * (77072373891253921761742121891657046708953177312526413668337220474576002130753124360134665828341279478621475069350028972271225924073885121 : Int) * (5648352866345237097454650110016953971700058776414391538256011803433169063200156094696666464952874761207049873258947653124152608217746804034004377822821242303471 : Int) = (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281 : Int) * 1943611100591 * 2906112680992470408811773146597689240435406257618649348114646000271048707758443192885359904539353092614202602323043902739202128295561980589289311681 := rfl
  have hBridge32 : ((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) = N3.frac (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281) (5648352866345237097454650110016953971700058776414391538256011803433169063200156094696666464952874761207049873258947653124152608217746804034004377822821242303471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1943611100591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-255412154961 : Int) * (-255412154961 : Int) * (3777624110340558320549281 : Int) = (65235368901821876911521 : Int) * 1943611100591 * 1943611100591 := rfl
  have hBridge37 : (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) = N3.frac (65235368901821876911521) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082P01LogY ^ 2) = (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogY) := pow_two q11EdgeS004G031082P01LogY
  have hBridge39 : (q11EdgeS004G031082P01LogY ^ 2) = N3.frac (65235368901821876911521) (3777624110340558320549281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3777624110340558320549281 - (65235368901821876911521 : Int) * 1) * (3777624110340558320549281 : Int) = (3712388741438736443637760 : Int) * 1 * 3777624110340558320549281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2)) = N3.frac (3712388741438736443637760) (3777624110340558320549281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5648352866345237097454650110016953971700058776414391538256011803433169063200156094696666464952874761207049873258947653124152608217746804034004377822821242303471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3777624110340558320549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5550812091466373827491054916285866895938843405651833878462208888779610832791080187713850222366992127701156940387512464288191626653881809736665993373557100380160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3712388741438736443637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281 : Int) * 3777624110340558320549281 * (5550812091466373827491054916285866895938843405651833878462208888779610832791080187713850222366992127701156940387512464288191626653881809736665993373557100380160 : Int) = (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281 : Int) * 5648352866345237097454650110016953971700058776414391538256011803433169063200156094696666464952874761207049873258947653124152608217746804034004377822821242303471 * (3712388741438736443637760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))) = N3.frac (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281) (5550812091466373827491054916285866895938843405651833878462208888779610832791080187713850222366992127701156940387512464288191626653881809736665993373557100380160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5550812091466373827491054916285866895938843405651833878462208888779610832791080187713850222366992127701156940387512464288191626653881809736665993373557100380160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2775406045733186913745527458142933447969421702825916939231104444389805416395540093856925111183496063850578470193756232144095813326940904868332996686778550190080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281 : Int) * (2775406045733186913745527458142933447969421702825916939231104444389805416395540093856925111183496063850578470193756232144095813326940904868332996686778550190080 : Int) = (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281 : Int) * 1 * 5550812091466373827491054916285866895938843405651833878462208888779610832791080187713850222366992127701156940387512464288191626653881809736665993373557100380160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2)))) = N3.frac (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281) (2775406045733186913745527458142933447969421702825916939231104444389805416395540093856925111183496063850578470193756232144095813326940904868332996686778550190080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G031082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G031082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G031082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((52756217051 : Int) * 1099511627776 - (844099472815 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G031082P01LogUp - q11EdgeS004G031082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (844099472815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (844099472815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (844099472815 : Int) = (1 : Int) * 1099511627776 * (844099472815 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082P01LogUp - q11EdgeS004G031082P01LogDown) / q11EdgeS004G031082P01LogDown) = N3.frac (1) (844099472815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2775406045733186913745527458142933447969421702825916939231104444389805416395540093856925111183496063850578470193756232144095813326940904868332996686778550190080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-152175532437741786621055831530609040246043402750438047738283382122308413239888361180290846856785713481720120964049386257645683826554719384 : Int) * 2775406045733186913745527458142933447969421702825916939231104444389805416395540093856925111183496063850578470193756232144095813326940904868332996686778550190080 - (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281 : Int) * 575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535) * (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 : Int) = (-56493473335947546427736382995396599184541152347787175836746102429151891321884932751790302295638113807525558702850143699159047017648221752205498305516523540750621 : Int) * 575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 * 2775406045733186913745527458142933447969421702825916939231104444389805416395540093856925111183496063850578470193756232144095813326940904868332996686778550190080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))))) = N3.frac (-56493473335947546427736382995396599184541152347787175836746102429151891321884932751790302295638113807525558702850143699159047017648221752205498305516523540750621) (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-56493473335947546427736382995396599184541152347787175836746102429151891321884932751790302295638113807525558702850143699159047017648221752205498305516523540750621 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160) * (20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 : Int) = (22865897893184296124823972294019056491224078703433140666813784620534666186477126623821656275043865257726244929242121355445833838595854681273312606990786866194738858452379560819 : Int) * 213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))))) + ((q11EdgeS004G031082P01LogK : Rat) * L2.lo)) = N3.frac (22865897893184296124823972294019056491224078703433140666813784620534666186477126623821656275043865257726244929242121355445833838595854681273312606990786866194738858452379560819) (20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2775406045733186913745527458142933447969421702825916939231104444389805416395540093856925111183496063850578470193756232144095813326940904868332996686778550190080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-152175532437741786621055831530609040246043402750438047738283382122308413239888361180290846856785713481720120964049386257645683826554719384 : Int) * 2775406045733186913745527458142933447969421702825916939231104444389805416395540093856925111183496063850578470193756232144095813326940904868332996686778550190080 + (19685221103525077227609048957912860067094763989840305894262934615056427816991783182705619239376254299786677477075227821415577927840999566938164235281 : Int) * 575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535) * (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 : Int) = (-56493473332916022377793521102344805645022571897454582182310695321435399391166242867973567685501448444661615540682995367689461933150222751317984372208046248517347 : Int) * 575657024104198523123762430804170011666617324982456191961193831757437585079831565316067143342541755879571702471520679416743451330616491535 * 2775406045733186913745527458142933447969421702825916939231104444389805416395540093856925111183496063850578470193756232144095813326940904868332996686778550190080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))))) = N3.frac (-56493473332916022377793521102344805645022571897454582182310695321435399391166242867973567685501448444661615540682995367689461933150222751317984372208046248517347) (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844099472815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-56493473332916022377793521102344805645022571897454582182310695321435399391166242867973567685501448444661615540682995367689461933150222751317984372208046248517347 : Int) * 844099472815 + (1 : Int) * 213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160) * (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 : Int) = (-56493473332662845741148122947786540362382968883768099252058238042129054368854294515187228447386018425180388177660436527205394227347203131141378623506751058566883 : Int) * 213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 * 844099472815 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))))) + ((q11EdgeS004G031082P01LogUp - q11EdgeS004G031082P01LogDown) / q11EdgeS004G031082P01LogDown)) = N3.frac (-56493473332662845741148122947786540362382968883768099252058238042129054368854294515187228447386018425180388177660436527205394227347203131141378623506751058566883) (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56493473332662845741148122947786540362382968883768099252058238042129054368854294515187228447386018425180388177660436527205394227347203131141378623506751058566883 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160) * (20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 : Int) = (22865897893497549593052853422201750888852385539806764356052824549853859851187383993915870131013962661900967313915427397715220308886120439865375598825629679832802411450899829901 : Int) * 213706265521455392358405614277005875493645471117595604320795042218015017062456587226983233561129196916494542204919229875095377626174449674861640744881948364636160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))))) + ((q11EdgeS004G031082P01LogUp - q11EdgeS004G031082P01LogDown) / q11EdgeS004G031082P01LogDown)) + ((q11EdgeS004G031082P01LogK : Rat) * L2.hi)) = N3.frac (22865897893497549593052853422201750888852385539806764356052824549853859851187383993915870131013962661900967313915427397715220308886120439865375598825629679832802411450899829901) (20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1233589728353 : Int) * 20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 ≤ (22865897893184296124823972294019056491224078703433140666813784620534666186477126623821656275043865257726244929242121355445833838595854681273312606990786866194738858452379560819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1856128841233838364171303765458382115042033511420025450166917651057071637185002511959636990861004580966816162641292115690315579653403707745139268141966416215907096690681708544 rfl
  have hInt115 : (22865897893184296124823972294019056491224078703433140666813784620534666186477126623821656275043865257726244929242121355445833838595854681273312606990786866194738858452379560819 : Int) * 1099511627776 < ((1233589728353 : Int)+1) * 20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18524488827056814135829231653720187248899680881966396165509489420820886380398519066541419066223002388150781627592246500022363103262708207353207513100589999784092903309318291455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))))) + ((q11EdgeS004G031082P01LogK : Rat) * L2.lo))) = N3.frac (1233589728353) 1099511627776 := root129_rdn_cert (1233589728353 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1233589728370 : Int)-1) * 20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 < (22865897893497549593052853422201750888852385539806764356052824549853859851187383993915870131013962661900967313915427397715220308886120439865375598825629679832802411450899829901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20192076907397987347524362908456715767926470684128447052551018266371591752038596512678152522938080160136412029934053305968624090190251172428209744544133430156973874370026930175 rfl
  have hInt119 : (22865897893497549593052853422201750888852385539806764356052824549853859851187383993915870131013962661900967313915427397715220308886120439865375598825629679832802411450899829901 : Int) * 1099511627776 ≤ (1233589728370 : Int) * 20380617668290652500000535419178569363941714393386421615676407071877958017583521578501056057084006969117597790233538615712678682916111915098346781242556416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188540760892665152476172510721853596015243709257974563125388805506366265544925065822903534145926808981185760299485309744054592725860742670137036698422985843026125629973069824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))))) + ((q11EdgeS004G031082P01LogUp - q11EdgeS004G031082P01LogDown) / q11EdgeS004G031082P01LogDown)) + ((q11EdgeS004G031082P01LogK : Rat) * L2.hi))) = N3.frac (1233589728370) 1099511627776 := root129_rup_cert (1233589728370 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082P01LogPositive.lo = N3.frac (1233589728353) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G031082P01LogPositive.hi = N3.frac (616794864185) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1233589728353 : Int) * 1099511627776 = (1233589728353 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))))) + ((q11EdgeS004G031082P01LogK : Rat) * L2.lo))) = q11EdgeS004G031082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1233589728370 : Int) * 549755813888 = (616794864185 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082P01LogY * q11EdgeS004G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P01LogY) * q11EdgeS004G031082P01LogP6) / ((1 : Rat) - (q11EdgeS004G031082P01LogY ^ 2))))) + ((q11EdgeS004G031082P01LogUp - q11EdgeS004G031082P01LogDown) / q11EdgeS004G031082P01LogDown)) + ((q11EdgeS004G031082P01LogK : Rat) * L2.hi))) = q11EdgeS004G031082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082P01LogValue : QI := ⟨((1233589728353 : Rat) / 1099511627776), ((616794864185 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082P01LogValue_exact : logI q11EdgeS004G031082P01LogArgument = q11EdgeS004G031082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082P01LogArgument q11EdgeS004G031082P01LogK q11EdgeS004G031082P01LogPositive q11EdgeS004G031082P01LogValue q11EdgeS004G031082P01LogK_exact q11EdgeS004G031082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P01LogArgument = N3.frac (31315478501756309277072710407648756373978369) (10197771071694625798943297442010110006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10197771071694625798943297442010110006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10197771071694625798943297442010110006249999 rfl
  have hInt7 : (0 : Int) * 10197771071694625798943297442010110006250000 < (31315478501756309277072710407648756373978369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31315478501756309277072710407648756373978368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P01LogPositive.lo = N3.frac (1233589728353) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082P01LogPositive.hi = N3.frac (616794864185) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G031082P01LogValue.lo = N3.frac (1233589728353) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082P01LogValue.hi = N3.frac (616794864185) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1233589728353 : Int) * 1099511627776 = (1233589728353 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082P01LogPositive.lo = q11EdgeS004G031082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (616794864185 : Int) * 549755813888 = (616794864185 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G031082P01LogPositive.hi = q11EdgeS004G031082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082P01AtanMagnitude : Rat := ((4714328991583824814463 : Rat) / 3015058981325000000000)
def q11EdgeS004G031082P01AtanReduced : Rat := ((3015058981325000000000 : Rat) / 4714328991583824814463)
def q11EdgeS004G031082P01AtanRatio : Rat := ((-2082751049451474443389 : Rat) / 27902492910310299257852)
def q11EdgeS004G031082P01AtanDown : Rat := ((-82071842255 : Rat) / 1099511627776)
def q11EdgeS004G031082P01AtanUp : Rat := ((-41035921127 : Rat) / 549755813888)
def q11EdgeS004G031082P01AtanIndex : Nat := 3
theorem q11EdgeS004G031082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082P01AtanArgument = q11EdgeS004G031082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082P01AtanArgument = N3.frac (4714328991583824814463) (3015058981325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3015058981325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3015058981324999999999 rfl
  have hInt5 : (0 : Int) * 3015058981325000000000 ≤ (4714328991583824814463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4714328991583824814463 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P01AtanMagnitude = N3.frac (4714328991583824814463) (3015058981325000000000) := rfl
  have hInt8 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4714328991583824814463 : Int) * 3015058981325000000000 = (4714328991583824814463 : Int) * 3015058981325000000000 := rfl
  have hBridge11 : q11EdgeS004G031082P01AtanArgument = q11EdgeS004G031082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082P01AtanMagnitude = q11EdgeS004G031082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G031082P01AtanMagnitude = N3.frac (4714328991583824814463) (3015058981325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3015058981325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3015058981324999999999 rfl
  have hInt5 : (1 : Int) * 3015058981325000000000 < (4714328991583824814463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1699270010258824814462 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3015058981325000000000 * (4714328991583824814463 : Int) = (3015058981325000000000 : Int) * 1 * (4714328991583824814463 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082P01AtanMagnitude) = N3.frac (3015058981325000000000) (4714328991583824814463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082P01AtanReduced = N3.frac (3015058981325000000000) (4714328991583824814463) := rfl
  have hInt14 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3015058981325000000000 : Int) * 4714328991583824814463 = (3015058981325000000000 : Int) * 4714328991583824814463 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082P01AtanMagnitude) = q11EdgeS004G031082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082P01AtanIndex_exact : atIdx q11EdgeS004G031082P01AtanReduced = q11EdgeS004G031082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G031082P01AtanReduced = N3.frac (3015058981325000000000) (4714328991583824814463) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4714328991583824814463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4714328991583824814462 rfl
  have hInt12 : (1 : Int) * 4714328991583824814463 ≤ (3015058981325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19406142859016175185537 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4714328991583824814463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4714328991583824814462 rfl
  have hInt24 : (3 : Int) * 4714328991583824814463 ≤ (3015058981325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9977484875848525556611 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (4714328991583824814463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4714328991583824814462 rfl
  have hInt36 : (5 : Int) * 4714328991583824814463 ≤ (3015058981325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548826892680875927685 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G031082P01AtanIndex]
theorem q11EdgeS004G031082P01AtanRatio_exact : (q11EdgeS004G031082P01AtanReduced - (q11EdgeS004G031082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082P01AtanReduced * ((q11EdgeS004G031082P01AtanIndex : Rat) / 4)) = q11EdgeS004G031082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G031082P01AtanReduced = N3.frac (3015058981325000000000) (4714328991583824814463) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G031082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G031082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18857315966335299257852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3015058981325000000000 : Int) * 4 - (3 : Int) * 4714328991583824814463) * (18857315966335299257852 : Int) = (-2082751049451474443389 : Int) * 4714328991583824814463 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082P01AtanReduced - ((q11EdgeS004G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2082751049451474443389) (18857315966335299257852) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3015058981325000000000 : Int) * (3 : Int) * (4714328991583824814463 : Int) = (2261294235993750000000 : Int) * 4714328991583824814463 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082P01AtanReduced * ((q11EdgeS004G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2261294235993750000000) (4714328991583824814463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4714328991583824814463 + (2261294235993750000000 : Int) * 1) * (4714328991583824814463 : Int) = (6975623227577574814463 : Int) * 1 * 4714328991583824814463 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082P01AtanReduced * ((q11EdgeS004G031082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6975623227577574814463) (4714328991583824814463) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18857315966335299257852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4714328991583824814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27902492910310299257852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6975623227577574814463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2082751049451474443389 : Int) * 4714328991583824814463 * (27902492910310299257852 : Int) = (-2082751049451474443389 : Int) * 18857315966335299257852 * (6975623227577574814463 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P01AtanReduced - ((q11EdgeS004G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P01AtanReduced * ((q11EdgeS004G031082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2082751049451474443389) (27902492910310299257852) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082P01AtanRatio = N3.frac (-2082751049451474443389) (27902492910310299257852) := rfl
  have hInt35 : (27902492910310299257852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (27902492910310299257852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2082751049451474443389 : Int) * 27902492910310299257852 = (-2082751049451474443389 : Int) * 27902492910310299257852 := rfl
  have hBridge38 : ((q11EdgeS004G031082P01AtanReduced - ((q11EdgeS004G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P01AtanReduced * ((q11EdgeS004G031082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082P01AtanDown_exact : rdn q11EdgeS004G031082P01AtanRatio = q11EdgeS004G031082P01AtanDown := by
  have hBridge1 : q11EdgeS004G031082P01AtanRatio = N3.frac (-2082751049451474443389) (27902492910310299257852) := rfl
  have hInt2 : 0 < (27902492910310299257852 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-82071842255 : Int) * 27902492910310299257852 ≤ (-2082751049451474443389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21679806618369962163396 rfl
  have hInt4 : (-2082751049451474443389 : Int) * 1099511627776 < ((-82071842255 : Int)+1) * 27902492910310299257852 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6222686291940337094455 rfl
  have hBridge5 : (rdn q11EdgeS004G031082P01AtanRatio) = N3.frac (-82071842255) 1099511627776 := root129_rdn_cert (-82071842255 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82071842255 : Int) * 1099511627776 = (-82071842255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082P01AtanRatio) = q11EdgeS004G031082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082P01AtanUp_exact : rup q11EdgeS004G031082P01AtanRatio = q11EdgeS004G031082P01AtanUp := by
  have hBridge1 : q11EdgeS004G031082P01AtanRatio = N3.frac (-2082751049451474443389) (27902492910310299257852) := rfl
  have hInt2 : 0 < (27902492910310299257852 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-82071842254 : Int)-1) * 27902492910310299257852 < (-2082751049451474443389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21679806618369962163395 rfl
  have hInt4 : (-2082751049451474443389 : Int) * 1099511627776 ≤ (-82071842254 : Int) * 27902492910310299257852 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6222686291940337094456 rfl
  have hBridge5 : (rup q11EdgeS004G031082P01AtanRatio) = N3.frac (-82071842254) 1099511627776 := root129_rup_cert (-82071842254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P01AtanUp = N3.frac (-41035921127) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82071842254 : Int) * 549755813888 = (-41035921127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082P01AtanRatio) = q11EdgeS004G031082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082P01AtanH0 : Rat := ((1786186707072516602648402532389895550908139789938652175988136823696211384316241560685631092969663013125099521407859666309793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G031082P01AtanH1 : Rat := ((491770048331728839780957546165595811230864319333010296640263631580380100521468097421159311994278591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G031082P01AtanH2 : Rat := ((1219573076606062520701343328112482985068733342044536246805824479889638529893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G031082P01AtanH3 : Rat := ((144064504285857306795485894551736623874108166435199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G031082P01AtanH4 : Rat := ((13237561930140754490402711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P01AtanP1 : Rat := ((6735787291129603485025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082P01AtanP2 : Rat := ((45370830431343081695618204697880625399250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082P01AtanP3 : Rat := ((305608263007436995488500220971396216800083317081976288023409390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082P01AtanP4 : Rat := ((2058512254029687448632864747178247142595857435479290337635622724404176572682311562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082P01AtanP5 : Rat := ((13865700679327722615292381282119485157738007627700427598711301644883833729262318406306106888770354462900390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082P01AtanP6 : Rat := ((93396410418422783546414086914265113642448565081227207409115241741151599296953218938987087824935379598494380146106999569433837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082P01AtanH6_exact : hsum (-q11EdgeS004G031082P01AtanDown ^ 2) 6 0 = q11EdgeS004G031082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge8 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (-6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082P01AtanH5_exact : hsum (-q11EdgeS004G031082P01AtanDown ^ 2) 5 1 = q11EdgeS004G031082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge8 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (-6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6735787291129603485025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH6)) = q11EdgeS004G031082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P01AtanDown ^ 2) 5 0 q11EdgeS004G031082P01AtanH6 q11EdgeS004G031082P01AtanH5 q11EdgeS004G031082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0b23ccd1282f2b9 : q11EdgeS004G031082P01AtanH4 = N3.frac (13237561930140754490402711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanH4_exact : hsum (-q11EdgeS004G031082P01AtanDown ^ 2) 4 2 = q11EdgeS004G031082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge8 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (-6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P01AtanH4 = N3.frac (13237561930140754490402711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c0b23ccd1282f2b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6735787291129603485025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6735787291129603485025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH5) = N3.frac (-6735787291129603485025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6735787291129603485025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13237561930140754490402711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH5)) = N3.frac (13237561930140754490402711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13237561930140754490402711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13237561930140754490402711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH5)) = q11EdgeS004G031082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P01AtanDown ^ 2) 4 1 q11EdgeS004G031082P01AtanH5 q11EdgeS004G031082P01AtanH4 q11EdgeS004G031082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04524a45a68696f2 : q11EdgeS004G031082P01AtanH3 = N3.frac (144064504285857306795485894551736623874108166435199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanH3_exact : hsum (-q11EdgeS004G031082P01AtanDown ^ 2) 3 3 = q11EdgeS004G031082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge8 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (-6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P01AtanH3 = N3.frac (144064504285857306795485894551736623874108166435199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04524a45a68696f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P01AtanH4 = N3.frac (13237561930140754490402711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c0b23ccd1282f2b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6735787291129603485025 : Int) * (13237561930140754490402711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-89165401414583158096986269596485010261307902775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH4) = N3.frac (-89165401414583158096986269596485010261307902775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-89165401414583158096986269596485010261307902775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144064504285857306795485894551736623874108166435199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH4)) = N3.frac (144064504285857306795485894551736623874108166435199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144064504285857306795485894551736623874108166435199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144064504285857306795485894551736623874108166435199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH4)) = q11EdgeS004G031082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P01AtanDown ^ 2) 3 2 q11EdgeS004G031082P01AtanH4 q11EdgeS004G031082P01AtanH3 q11EdgeS004G031082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e92213e7a1aa799a : q11EdgeS004G031082P01AtanH2 = N3.frac (1219573076606062520701343328112482985068733342044536246805824479889638529893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanH2_exact : hsum (-q11EdgeS004G031082P01AtanDown ^ 2) 2 4 = q11EdgeS004G031082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge8 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (-6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P01AtanH2 = N3.frac (1219573076606062520701343328112482985068733342044536246805824479889638529893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e92213e7a1aa799a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P01AtanH3 = N3.frac (144064504285857306795485894551736623874108166435199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04524a45a68696f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6735787291129603485025 : Int) * (144064504285857306795485894551736623874108166435199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-970387857071563939976367980471909279942599698053538234489723521229394975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH3) = N3.frac (-970387857071563939976367980471909279942599698053538234489723521229394975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-970387857071563939976367980471909279942599698053538234489723521229394975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219573076606062520701343328112482985068733342044536246805824479889638529893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH3)) = N3.frac (1219573076606062520701343328112482985068733342044536246805824479889638529893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219573076606062520701343328112482985068733342044536246805824479889638529893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219573076606062520701343328112482985068733342044536246805824479889638529893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH3)) = q11EdgeS004G031082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P01AtanDown ^ 2) 2 3 q11EdgeS004G031082P01AtanH3 q11EdgeS004G031082P01AtanH2 q11EdgeS004G031082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_83b5d75bc9630a8e : q11EdgeS004G031082P01AtanH1 = N3.frac (491770048331728839780957546165595811230864319333010296640263631580380100521468097421159311994278591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanH1_exact : hsum (-q11EdgeS004G031082P01AtanDown ^ 2) 1 5 = q11EdgeS004G031082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge8 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (-6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P01AtanH1 = N3.frac (491770048331728839780957546165595811230864319333010296640263631580380100521468097421159311994278591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83b5d75bc9630a8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P01AtanH2 = N3.frac (1219573076606062520701343328112482985068733342044536246805824479889638529893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e92213e7a1aa799a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6735787291129603485025 : Int) * (1219573076606062520701343328112482985068733342044536246805824479889638529893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1642956966001389252292467959570727242360425331376493217502979826552656133859869634144930088070465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH2) = N3.frac (-1642956966001389252292467959570727242360425331376493217502979826552656133859869634144930088070465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1642956966001389252292467959570727242360425331376493217502979826552656133859869634144930088070465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491770048331728839780957546165595811230864319333010296640263631580380100521468097421159311994278591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH2)) = N3.frac (491770048331728839780957546165595811230864319333010296640263631580380100521468097421159311994278591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491770048331728839780957546165595811230864319333010296640263631580380100521468097421159311994278591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491770048331728839780957546165595811230864319333010296640263631580380100521468097421159311994278591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH2)) = q11EdgeS004G031082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P01AtanDown ^ 2) 1 4 q11EdgeS004G031082P01AtanH2 q11EdgeS004G031082P01AtanH1 q11EdgeS004G031082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a85ad805931348f1 : q11EdgeS004G031082P01AtanH0 = N3.frac (1786186707072516602648402532389895550908139789938652175988136823696211384316241560685631092969663013125099521407859666309793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanH0_exact : hsum (-q11EdgeS004G031082P01AtanDown ^ 2) 0 6 = q11EdgeS004G031082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge8 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (-6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P01AtanH0 = N3.frac (1786186707072516602648402532389895550908139789938652175988136823696211384316241560685631092969663013125099521407859666309793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a85ad805931348f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P01AtanH1 = N3.frac (491770048331728839780957546165595811230864319333010296640263631580380100521468097421159311994278591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83b5d75bc9630a8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6735787291129603485025 : Int) * (491770048331728839780957546165595811230864319333010296640263631580380100521468097421159311994278591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3312458441711049983149453808191678002346324491999718403510110386457417741429387192713136853472504059981376769254346599775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH1) = N3.frac (-3312458441711049983149453808191678002346324491999718403510110386457417741429387192713136853472504059981376769254346599775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3312458441711049983149453808191678002346324491999718403510110386457417741429387192713136853472504059981376769254346599775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786186707072516602648402532389895550908139789938652175988136823696211384316241560685631092969663013125099521407859666309793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH1)) = N3.frac (1786186707072516602648402532389895550908139789938652175988136823696211384316241560685631092969663013125099521407859666309793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786186707072516602648402532389895550908139789938652175988136823696211384316241560685631092969663013125099521407859666309793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786186707072516602648402532389895550908139789938652175988136823696211384316241560685631092969663013125099521407859666309793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P01AtanDown ^ 2)) * q11EdgeS004G031082P01AtanH1)) = q11EdgeS004G031082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P01AtanDown ^ 2) 0 5 q11EdgeS004G031082P01AtanH1 q11EdgeS004G031082P01AtanH0 q11EdgeS004G031082P01AtanH1_exact hBridge33
theorem q11EdgeS004G031082P01AtanP0_exact : (q11EdgeS004G031082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_49ec066102288555 : q11EdgeS004G031082P01AtanP1 = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanP1_exact : (q11EdgeS004G031082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G031082P01AtanP1 = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49ec066102288555
  have hBridge2 : q11EdgeS004G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge10 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6735787291129603485025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P01AtanP0 * (q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6735787291129603485025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6735787291129603485025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P01AtanP0 * (q11EdgeS004G031082P01AtanDown ^ 2)) = q11EdgeS004G031082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01AtanDown ^ 2) 0 q11EdgeS004G031082P01AtanP0 q11EdgeS004G031082P01AtanP1 q11EdgeS004G031082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fae40ede495b50f6 : q11EdgeS004G031082P01AtanP2 = N3.frac (45370830431343081695618204697880625399250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanP2_exact : (q11EdgeS004G031082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G031082P01AtanP2 = N3.frac (45370830431343081695618204697880625399250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fae40ede495b50f6
  have hBridge2 : q11EdgeS004G031082P01AtanP1 = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49ec066102288555
  have hBridge3 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge10 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6735787291129603485025 : Int) * (6735787291129603485025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (45370830431343081695618204697880625399250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P01AtanP1 * (q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (45370830431343081695618204697880625399250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45370830431343081695618204697880625399250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (45370830431343081695618204697880625399250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P01AtanP1 * (q11EdgeS004G031082P01AtanDown ^ 2)) = q11EdgeS004G031082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01AtanDown ^ 2) 1 q11EdgeS004G031082P01AtanP1 q11EdgeS004G031082P01AtanP2 q11EdgeS004G031082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_363a5ed0a502e3eb : q11EdgeS004G031082P01AtanP3 = N3.frac (305608263007436995488500220971396216800083317081976288023409390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanP3_exact : (q11EdgeS004G031082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G031082P01AtanP3 = N3.frac (305608263007436995488500220971396216800083317081976288023409390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_363a5ed0a502e3eb
  have hBridge2 : q11EdgeS004G031082P01AtanP2 = N3.frac (45370830431343081695618204697880625399250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fae40ede495b50f6
  have hBridge3 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge10 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45370830431343081695618204697880625399250625 : Int) * (6735787291129603485025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (305608263007436995488500220971396216800083317081976288023409390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P01AtanP2 * (q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (305608263007436995488500220971396216800083317081976288023409390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305608263007436995488500220971396216800083317081976288023409390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (305608263007436995488500220971396216800083317081976288023409390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P01AtanP2 * (q11EdgeS004G031082P01AtanDown ^ 2)) = q11EdgeS004G031082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01AtanDown ^ 2) 2 q11EdgeS004G031082P01AtanP2 q11EdgeS004G031082P01AtanP3 q11EdgeS004G031082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_432cf88cd3cab485 : q11EdgeS004G031082P01AtanP4 = N3.frac (2058512254029687448632864747178247142595857435479290337635622724404176572682311562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanP4_exact : (q11EdgeS004G031082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G031082P01AtanP4 = N3.frac (2058512254029687448632864747178247142595857435479290337635622724404176572682311562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_432cf88cd3cab485
  have hBridge2 : q11EdgeS004G031082P01AtanP3 = N3.frac (305608263007436995488500220971396216800083317081976288023409390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_363a5ed0a502e3eb
  have hBridge3 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge10 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305608263007436995488500220971396216800083317081976288023409390625 : Int) * (6735787291129603485025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2058512254029687448632864747178247142595857435479290337635622724404176572682311562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P01AtanP3 * (q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (2058512254029687448632864747178247142595857435479290337635622724404176572682311562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2058512254029687448632864747178247142595857435479290337635622724404176572682311562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2058512254029687448632864747178247142595857435479290337635622724404176572682311562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P01AtanP3 * (q11EdgeS004G031082P01AtanDown ^ 2)) = q11EdgeS004G031082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01AtanDown ^ 2) 3 q11EdgeS004G031082P01AtanP3 q11EdgeS004G031082P01AtanP4 q11EdgeS004G031082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d5be721298eb129 : q11EdgeS004G031082P01AtanP5 = N3.frac (13865700679327722615292381282119485157738007627700427598711301644883833729262318406306106888770354462900390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanP5_exact : (q11EdgeS004G031082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G031082P01AtanP5 = N3.frac (13865700679327722615292381282119485157738007627700427598711301644883833729262318406306106888770354462900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d5be721298eb129
  have hBridge2 : q11EdgeS004G031082P01AtanP4 = N3.frac (2058512254029687448632864747178247142595857435479290337635622724404176572682311562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_432cf88cd3cab485
  have hBridge3 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge10 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2058512254029687448632864747178247142595857435479290337635622724404176572682311562890625 : Int) * (6735787291129603485025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13865700679327722615292381282119485157738007627700427598711301644883833729262318406306106888770354462900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P01AtanP4 * (q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (13865700679327722615292381282119485157738007627700427598711301644883833729262318406306106888770354462900390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13865700679327722615292381282119485157738007627700427598711301644883833729262318406306106888770354462900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13865700679327722615292381282119485157738007627700427598711301644883833729262318406306106888770354462900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P01AtanP4 * (q11EdgeS004G031082P01AtanDown ^ 2)) = q11EdgeS004G031082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01AtanDown ^ 2) 4 q11EdgeS004G031082P01AtanP4 q11EdgeS004G031082P01AtanP5 q11EdgeS004G031082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_129a6de0d606753d : q11EdgeS004G031082P01AtanP6 = N3.frac (93396410418422783546414086914265113642448565081227207409115241741151599296953218938987087824935379598494380146106999569433837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanP6_exact : (q11EdgeS004G031082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G031082P01AtanP6 = N3.frac (93396410418422783546414086914265113642448565081227207409115241741151599296953218938987087824935379598494380146106999569433837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_129a6de0d606753d
  have hBridge2 : q11EdgeS004G031082P01AtanP5 = N3.frac (13865700679327722615292381282119485157738007627700427598711301644883833729262318406306106888770354462900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d5be721298eb129
  have hBridge3 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82071842255 : Int) * (-82071842255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6735787291129603485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P01AtanDown ^ 2) = (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanDown) := pow_two q11EdgeS004G031082P01AtanDown
  have hBridge10 : (q11EdgeS004G031082P01AtanDown ^ 2) = N3.frac (6735787291129603485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13865700679327722615292381282119485157738007627700427598711301644883833729262318406306106888770354462900390625 : Int) * (6735787291129603485025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (93396410418422783546414086914265113642448565081227207409115241741151599296953218938987087824935379598494380146106999569433837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P01AtanP5 * (q11EdgeS004G031082P01AtanDown ^ 2)) = N3.frac (93396410418422783546414086914265113642448565081227207409115241741151599296953218938987087824935379598494380146106999569433837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93396410418422783546414086914265113642448565081227207409115241741151599296953218938987087824935379598494380146106999569433837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (93396410418422783546414086914265113642448565081227207409115241741151599296953218938987087824935379598494380146106999569433837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P01AtanP5 * (q11EdgeS004G031082P01AtanDown ^ 2)) = q11EdgeS004G031082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P01AtanDown ^ 2) 5 q11EdgeS004G031082P01AtanP5 q11EdgeS004G031082P01AtanP6 q11EdgeS004G031082P01AtanP5_exact hBridge19
def q11EdgeS004G031082P01AtanSeries : QI := ⟨((-177223246575349439488631091132338712136129334312667765721659695369994629964531624323585097621736306239500780690478344839097900640533134812792648948036400790215 : Rat) / (693 * 2 ^ 520)), ((-177223246573185250513367356282909215459060576026430377040767644020391479039842792151964464419939641126457500016037158085066153739915502803905968027620411229497 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS004G031082P01AtanShifted : QI := ⟨((645371534028688927894184598174980495912251913680756485435833339450728184644508185504388936159773818078242512790515897812786185116721062523650525653978923194086520196018666893 : Rat) / (330448150634765625 * 2 ^ 520)), ((645371534029720893616098120532284474328365760895035227000906310165823135439225980762066216545193641217005820166390598720174576646049780769250531609321164184629435969793229427 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G031082P01AtanPositive : QI := ⟨((1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893 : Rat) / (330448150634765625 * 2 ^ 520)), ((1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G031082P01AtanValue : QI := ⟨((275372949367 : Rat) / 274877906944), ((550745898735 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f8830258dea0ac50 : q11EdgeS004G031082P01AtanSeries.lo = N3.frac (-177223246575349439488631091132338712136129334312667765721659695369994629964531624323585097621736306239500780690478344839097900640533134812792648948036400790215) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4deb4539fdd84e80 : q11EdgeS004G031082P01AtanSeries.hi = N3.frac (-177223246573185250513367356282909215459060576026430377040767644020391479039842792151964464419939641126457500016037158085066153739915502803905968027620411229497) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanSeries_exact : atser q11EdgeS004G031082P01AtanRatio = q11EdgeS004G031082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082P01AtanRatio q11EdgeS004G031082P01AtanDown q11EdgeS004G031082P01AtanUp q11EdgeS004G031082P01AtanH0 q11EdgeS004G031082P01AtanP6 q11EdgeS004G031082P01AtanSeries
    q11EdgeS004G031082P01AtanDown_exact q11EdgeS004G031082P01AtanUp_exact q11EdgeS004G031082P01AtanH0_exact q11EdgeS004G031082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P01AtanDown = N3.frac (-82071842255) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082P01AtanUp = N3.frac (-41035921127) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082P01AtanH0 = N3.frac (1786186707072516602648402532389895550908139789938652175988136823696211384316241560685631092969663013125099521407859666309793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a85ad805931348f1
  have hBridge7 : q11EdgeS004G031082P01AtanP6 = N3.frac (93396410418422783546414086914265113642448565081227207409115241741151599296953218938987087824935379598494380146106999569433837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_129a6de0d606753d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-82071842255 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82071842254 rfl
  have hBridge11 : q11EdgeS004G031082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-82071842255 : Int) * (1786186707072516602648402532389895550908139789938652175988136823696211384316241560685631092969663013125099521407859666309793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-146595633660833475458428207866046035810059170835333897515010864145752206774737758403066124707329422313711162502161854050554269057703215 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanH0) = N3.frac (-146595633660833475458428207866046035810059170835333897515010864145752206774737758403066124707329422313711162502161854050554269057703215) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G031082P01AtanDown) = N3.frac (82071842255) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-82071842255) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (82071842255 : Int) * (93396410418422783546414086914265113642448565081227207409115241741151599296953218938987087824935379598494380146106999569433837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7665215463044033237119306412137426116112687105297580628295073369295985599540513486875026741449927529976176002855297521013926863018616943359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G031082P01AtanDown) * q11EdgeS004G031082P01AtanP6) = N3.frac (7665215463044033237119306412137426116112687105297580628295073369295985599540513486875026741449927529976176002855297521013926863018616943359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7665215463044033237119306412137426116112687105297580628295073369295985599540513486875026741449927529976176002855297521013926863018616943359375 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (589631958695694864393792800933648162777899008099813894484236413022768123041577960528848210880763656152013538681176732385686681770662841796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G031082P01AtanDown) * q11EdgeS004G031082P01AtanP6) / (13 : Rat)) = N3.frac (589631958695694864393792800933648162777899008099813894484236413022768123041577960528848210880763656152013538681176732385686681770662841796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-146595633660833475458428207866046035810059170835333897515010864145752206774737758403066124707329422313711162502161854050554269057703215 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (589631958695694864393792800933648162777899008099813894484236413022768123041577960528848210880763656152013538681176732385686681770662841796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-177223246575349439488631091132338712136129334312667765721659695369994629964531624323585097621736306239500780690478344839097900640533134812792648948036400790215 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanH0) - (((-q11EdgeS004G031082P01AtanDown) * q11EdgeS004G031082P01AtanP6) / (13 : Rat))) = N3.frac (-177223246575349439488631091132338712136129334312667765721659695369994629964531624323585097621736306239500780690478344839097900640533134812792648948036400790215) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-146595633660833475458428207866046035810059170835333897515010864145752206774737758403066124707329422313711162502161854050554269057703215 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (589631958695694864393792800933648162777899008099813894484236413022768123041577960528848210880763656152013538681176732385686681770662841796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-177223246575348622258736338899256662339307240276314155553634469027936874812863174766966561994683013255880499952050918148333288529582048251051714809337670321465 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanH0) + (((-q11EdgeS004G031082P01AtanDown) * q11EdgeS004G031082P01AtanP6) / (13 : Rat))) = N3.frac (-177223246575348622258736338899256662339307240276314155553634469027936874812863174766966561994683013255880499952050918148333288529582048251051714809337670321465) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-41035921127 : Int) * 1099511627776 - (-82071842255 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G031082P01AtanUp - q11EdgeS004G031082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-177223246575348622258736338899256662339307240276314155553634469027936874812863174766966561994683013255880499952050918148333288529582048251051714809337670321465 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-177223246573185250513367356282909215459060576026430377040767644020391479039842792151964464419939641126457500016037158085066153739915502803905968027620411229497 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanH0) + (((-q11EdgeS004G031082P01AtanDown) * q11EdgeS004G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P01AtanUp - q11EdgeS004G031082P01AtanDown)) = N3.frac (-177223246573185250513367356282909215459060576026430377040767644020391479039842792151964464419939641126457500016037158085066153739915502803905968027620411229497) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G031082P01AtanSeries.lo = N3.frac (-177223246575349439488631091132338712136129334312667765721659695369994629964531624323585097621736306239500780690478344839097900640533134812792648948036400790215) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8830258dea0ac50
  have hBridge53 : q11EdgeS004G031082P01AtanSeries.hi = N3.frac (-177223246573185250513367356282909215459060576026430377040767644020391479039842792151964464419939641126457500016037158085066153739915502803905968027620411229497) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4deb4539fdd84e80
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-177223246575349439488631091132338712136129334312667765721659695369994629964531624323585097621736306239500780690478344839097900640533134812792648948036400790215 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-177223246575349439488631091132338712136129334312667765721659695369994629964531624323585097621736306239500780690478344839097900640533134812792648948036400790215 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanH0) - (((-q11EdgeS004G031082P01AtanDown) * q11EdgeS004G031082P01AtanP6) / (13 : Rat))) = q11EdgeS004G031082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-177223246573185250513367356282909215459060576026430377040767644020391479039842792151964464419939641126457500016037158085066153739915502803905968027620411229497 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-177223246573185250513367356282909215459060576026430377040767644020391479039842792151964464419939641126457500016037158085066153739915502803905968027620411229497 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G031082P01AtanDown * q11EdgeS004G031082P01AtanH0) + (((-q11EdgeS004G031082P01AtanDown) * q11EdgeS004G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P01AtanUp - q11EdgeS004G031082P01AtanDown)) = q11EdgeS004G031082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e2ce4e75f42cd223 : q11EdgeS004G031082P01AtanShifted.lo = N3.frac (645371534028688927894184598174980495912251913680756485435833339450728184644508185504388936159773818078242512790515897812786185116721062523650525653978923194086520196018666893) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5411a52ac543d15c : q11EdgeS004G031082P01AtanShifted.hi = N3.frac (645371534029720893616098120532284474328365760895035227000906310165823135439225980762066216545193641217005820166390598720174576646049780769250531609321164184629435969793229427) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanShifted_exact : atanS q11EdgeS004G031082P01AtanReduced = q11EdgeS004G031082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082P01AtanReduced q11EdgeS004G031082P01AtanRatio q11EdgeS004G031082P01AtanIndex q11EdgeS004G031082P01AtanSeries q11EdgeS004G031082P01AtanShifted
    q11EdgeS004G031082P01AtanIndex_exact q11EdgeS004G031082P01AtanRatio_exact q11EdgeS004G031082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082P01AtanSeries.lo = N3.frac (-177223246575349439488631091132338712136129334312667765721659695369994629964531624323585097621736306239500780690478344839097900640533134812792648948036400790215) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8830258dea0ac50
  have hBridge9 : q11EdgeS004G031082P01AtanSeries.hi = N3.frac (-177223246573185250513367356282909215459060576026430377040767644020391479039842792151964464419939641126457500016037158085066153739915502803905968027620411229497) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4deb4539fdd84e80
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-177223246575349439488631091132338712136129334312667765721659695369994629964531624323585097621736306239500780690478344839097900640533134812792648948036400790215 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (645371534028688927894184598174980495912251913680756485435833339450728184644508185504388936159773818078242512790515897812786185116721062523650525653978923194086520196018666893 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G031082P01AtanSeries.lo) = N3.frac (645371534028688927894184598174980495912251913680756485435833339450728184644508185504388936159773818078242512790515897812786185116721062523650525653978923194086520196018666893) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-177223246573185250513367356282909215459060576026430377040767644020391479039842792151964464419939641126457500016037158085066153739915502803905968027620411229497 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (645371534029720893616098120532284474328365760895035227000906310165823135439225980762066216545193641217005820166390598720174576646049780769250531609321164184629435969793229427 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G031082P01AtanSeries.hi) = N3.frac (645371534029720893616098120532284474328365760895035227000906310165823135439225980762066216545193641217005820166390598720174576646049780769250531609321164184629435969793229427) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082P01AtanShifted.lo = N3.frac (645371534028688927894184598174980495912251913680756485435833339450728184644508185504388936159773818078242512790515897812786185116721062523650525653978923194086520196018666893) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ce4e75f42cd223
  have hBridge21 : q11EdgeS004G031082P01AtanShifted.hi = N3.frac (645371534029720893616098120532284474328365760895035227000906310165823135439225980762066216545193641217005820166390598720174576646049780769250531609321164184629435969793229427) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5411a52ac543d15c
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (645371534028688927894184598174980495912251913680756485435833339450728184644508185504388936159773818078242512790515897812786185116721062523650525653978923194086520196018666893 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (645371534028688927894184598174980495912251913680756485435833339450728184644508185504388936159773818078242512790515897812786185116721062523650525653978923194086520196018666893 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G031082P01AtanSeries.lo) = q11EdgeS004G031082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (645371534029720893616098120532284474328365760895035227000906310165823135439225980762066216545193641217005820166390598720174576646049780769250531609321164184629435969793229427 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (645371534029720893616098120532284474328365760895035227000906310165823135439225980762066216545193641217005820166390598720174576646049780769250531609321164184629435969793229427 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G031082P01AtanSeries.hi) = q11EdgeS004G031082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a844076afff2a694 : q11EdgeS004G031082P01AtanPositive.lo = N3.frac (1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d16d6044c9c39b1 : q11EdgeS004G031082P01AtanPositive.hi = N3.frac (1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P01AtanPositive_exact : atanP q11EdgeS004G031082P01AtanMagnitude = q11EdgeS004G031082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082P01AtanMagnitude q11EdgeS004G031082P01AtanReduced q11EdgeS004G031082P01AtanShifted q11EdgeS004G031082P01AtanPositive
    q11EdgeS004G031082P01AtanReduced_exact q11EdgeS004G031082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P01AtanMagnitude = N3.frac (4714328991583824814463) (3015058981325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3015058981325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3015058981324999999999 rfl
  have hInt7 : (1 : Int) * 3015058981325000000000 < (4714328991583824814463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1699270010258824814462 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082P01AtanShifted.lo = N3.frac (645371534028688927894184598174980495912251913680756485435833339450728184644508185504388936159773818078242512790515897812786185116721062523650525653978923194086520196018666893) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ce4e75f42cd223
  have hBridge24 : q11EdgeS004G031082P01AtanShifted.hi = N3.frac (645371534029720893616098120532284474328365760895035227000906310165823135439225980762066216545193641217005820166390598720174576646049780769250531609321164184629435969793229427) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5411a52ac543d15c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (645371534029720893616098120532284474328365760895035227000906310165823135439225980762066216545193641217005820166390598720174576646049780769250531609321164184629435969793229427 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P01AtanShifted.hi) = N3.frac (1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (645371534028688927894184598174980495912251913680756485435833339450728184644508185504388936159773818078242512790515897812786185116721062523650525653978923194086520196018666893 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P01AtanShifted.lo) = N3.frac (1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082P01AtanPositive.lo = N3.frac (1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a844076afff2a694
  have hBridge46 : q11EdgeS004G031082P01AtanPositive.hi = N3.frac (1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d16d6044c9c39b1
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P01AtanShifted.hi) = q11EdgeS004G031082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P01AtanShifted.lo) = q11EdgeS004G031082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082P01AtanValue_exact : atanI q11EdgeS004G031082P01AtanArgument = q11EdgeS004G031082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082P01AtanArgument q11EdgeS004G031082P01AtanMagnitude q11EdgeS004G031082P01AtanPositive q11EdgeS004G031082P01AtanValue
    q11EdgeS004G031082P01AtanMagnitude_exact q11EdgeS004G031082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P01AtanArgument = N3.frac (4714328991583824814463) (3015058981325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3015058981325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3015058981324999999999 rfl
  have hInt7 : (0 : Int) * 3015058981325000000000 ≤ (4714328991583824814463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4714328991583824814463 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P01AtanPositive.lo = N3.frac (1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a844076afff2a694
  have hBridge10 : q11EdgeS004G031082P01AtanPositive.hi = N3.frac (1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d16d6044c9c39b1
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1101491797468 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 620199539053637079432080083954763585887451192558144129396703450245979804152200300410978988589239365144940946969389382562744267758744582893785152083069083949462973017613139968 rfl
  have hInt13 : (1136272541236471177920284081611207714666205994022805277452000022655147414882674146361672702508643847358892397218059639311381516850852688108218989312110754595638634778833386893 : Int) * 1099511627776 < ((1101491797468 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 514030306582376078527490145995999520355615276395777820159257008799330556302019432856074098401686425307841289080810182041949511634404705799193182726649700050537026982386860031 rfl
  have hBridge14 : (rdn q11EdgeS004G031082P01AtanPositive.lo) = N3.frac (1101491797468) 1099511627776 := root129_rdn_cert (1101491797468 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1101491797470 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 620628010363290361294446031721513270002537788003834244981227527377104553660627371420314486300177582061570905428734795554739491809695448707363271325828046398277913541473206271 rfl
  have hInt17 : (1136272541237503143647868753196691758872117692386837834548288325715011975425171743914576534696334769163990970028888969171033819560432404176842464164418742029646442226656543347 : Int) * 1099511627776 ≤ (1101491797470 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 513601835272722796665124198229249836240528680950087704574732931668205806793592361846738600690748208391211330621464769049954287583453839985615063483890737601722086458526793728 rfl
  have hBridge18 : (rup q11EdgeS004G031082P01AtanPositive.hi) = N3.frac (1101491797470) 1099511627776 := root129_rup_cert (1101491797470 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082P01AtanValue.lo = N3.frac (275372949367) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G031082P01AtanValue.hi = N3.frac (550745898735) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1101491797468 : Int) * 274877906944 = (275372949367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082P01AtanPositive.lo) = q11EdgeS004G031082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1101491797470 : Int) * 549755813888 = (550745898735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082P01AtanPositive.hi) = q11EdgeS004G031082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082P01 : EV := ⟨⟨((327356037027 : Rat) / 1099511627776), ((163678018521 : Rat) / 549755813888)⟩, ⟨((1233589728353 : Rat) / 2199023255552), ((616794864185 : Rat) / 1099511627776)⟩, ⟨((275372949367 : Rat) / 274877906944), ((550745898735 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G031082P01AtU_exact : edge q11EdgeS004G031082P01U q11EdgeS004G031082Y = q11EdgeS004G031082P01 := by
  refine q11Edge082_exact q11EdgeS004G031082P01U q11EdgeS004G031082Y q11EdgeS004G031082P01LogArgument q11EdgeS004G031082P01AtanArgument q11EdgeS004G031082P01LogValue q11EdgeS004G031082P01AtanValue q11EdgeS004G031082P01
    q11EdgeS004G031082P01LogArgument_exact q11EdgeS004G031082P01AtanArgument_exact q11EdgeS004G031082P01LogValue_exact q11EdgeS004G031082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P01U = N3.frac (4714328991583824814463) (3193394913206731122500) := rfl
  have hBridge5 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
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
  have hInt17 : 0 < (3193394913206731122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3193394913206731122499 rfl
  have hInt18 : (0 : Int) * 3193394913206731122500 ≤ (4714328991583824814463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4714328991583824814463 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082P01LogValue.lo = N3.frac (1233589728353) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082P01LogValue.hi = N3.frac (616794864185) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1233589728353 : Int) * (2199023255552 : Int) = (1233589728353 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.lo) = N3.frac (1233589728353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (616794864185 : Int) * (1099511627776 : Int) = (616794864185 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.hi) = N3.frac (616794864185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082P01AtanValue.lo = N3.frac (275372949367) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G031082P01AtanValue.hi = N3.frac (550745898735) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1233589728353 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-965433527199 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.lo) - (1 : Rat)) = N3.frac (-965433527199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4714328991583824814463 : Int) * (-965433527199 : Int) * (7022349678303062352999869317120000 : Int) = (-4551371266721276776102315839079137 : Int) * 3193394913206731122500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.lo) - (1 : Rat))) = N3.frac (-4551371266721276776102315839079137) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (275372949367 : Int) * (2743105343087133731640573952 : Int) = (2594580263134149448660234375 : Int) * 1277357965282692449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082P01AtanValue.lo) = N3.frac (2594580263134149448660234375) (2743105343087133731640573952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4551371266721276776102315839079137 : Int) * 2743105343087133731640573952 + (2594580263134149448660234375 : Int) * 7022349678303062352999869317120000) * (7022349678303062352999869317120000 : Int) = (2090754206902145812467884160920863 : Int) * 7022349678303062352999869317120000 * 2743105343087133731640573952 := rfl
  have hBridge57 : ((q11EdgeS004G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P01AtanValue.lo)) = N3.frac (2090754206902145812467884160920863) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((616794864185 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-482716763591 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.hi) - (1 : Rat)) = N3.frac (-482716763591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4714328991583824814463 : Int) * (-482716763591 : Int) * (3511174839151531176499934658560000 : Int) = (-2275685633320566591622695408616633 : Int) * 3193394913206731122500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.hi) - (1 : Rat))) = N3.frac (-2275685633320566591622695408616633) (3511174839151531176499934658560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (550745898735 : Int) * (5486210686174267463281147904 : Int) = (5189160526277720956637109375 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082P01AtanValue.hi) = N3.frac (5189160526277720956637109375) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2275685633320566591622695408616633 : Int) * 5486210686174267463281147904 + (5189160526277720956637109375 : Int) * 3511174839151531176499934658560000) * (3511174839151531176499934658560000 : Int) = (1045377103497174820625054591383367 : Int) * 3511174839151531176499934658560000 * 5486210686174267463281147904 := rfl
  have hBridge77 : ((q11EdgeS004G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P01AtanValue.hi)) = N3.frac (1045377103497174820625054591383367) (3511174839151531176499934658560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7022349678303062352999869317120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (327356037027 : Int) * 7022349678303062352999869317120000 ≤ (2090754206902145812467884160920863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3379418457750384795410079246450688 rfl
  have hInt80 : (2090754206902145812467884160920863 : Int) * 1099511627776 < ((327356037027 : Int)+1) * 7022349678303062352999869317120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3642931220552677557589790070669311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P01AtanValue.lo))) = N3.frac (327356037027) 1099511627776 := root129_rdn_cert (327356037027 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3511174839151531176499934658560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((327356037042 : Int)-1) * 3511174839151531176499934658560000 < (1045377103497174820625054591383367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3222852416515672719141346100641791 rfl
  have hInt84 : (1045377103497174820625054591383367 : Int) * 1099511627776 ≤ (327356037042 : Int) * 3511174839151531176499934658560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288322422635858457358588557918208 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P01AtanValue.hi))) = N3.frac (327356037042) 1099511627776 := root129_rup_cert (327356037042 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082P01.g.lo = N3.frac (327356037027) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (327356037027 : Int) * 1099511627776 = (327356037027 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P01AtanValue.lo))) = q11EdgeS004G031082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082P01.g.hi = N3.frac (163678018521) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (327356037042 : Int) * 549755813888 = (163678018521 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P01AtanValue.hi))) = q11EdgeS004G031082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082P01.l.lo = N3.frac (1233589728353) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1233589728353 : Int) * 2199023255552 = (1233589728353 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.lo) = q11EdgeS004G031082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082P01.l.hi = N3.frac (616794864185) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (616794864185 : Int) * 1099511627776 = (616794864185 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P01LogValue.hi) = q11EdgeS004G031082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082P01.a.lo = N3.frac (275372949367) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (275372949367 : Int) * 274877906944 = (275372949367 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G031082P01AtanValue.lo = q11EdgeS004G031082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082P01.a.hi = N3.frac (550745898735) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (550745898735 : Int) * 549755813888 = (550745898735 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G031082P01AtanValue.hi = q11EdgeS004G031082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082P01_exact : edge (q11EdgeS004G031082X - pinnedEdge 1) q11EdgeS004G031082Y = q11EdgeS004G031082P01 := by
  rw [q11EdgeS004G031082P01U_exact]
  exact q11EdgeS004G031082P01AtU_exact

end Li2Lean.P0.Q11Data
end
