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
def q11EdgeS004G031082P07U : Rat := ((579820701669694118147 : Rat) / 798348728301682780625)
def q11EdgeS004G031082P07LogArgument : Rat := ((904353337389020596199857496474687994713609 : Rat) / 637360691980914112433956090125631875390625)
def q11EdgeS004G031082P07AtanArgument : Rat := ((579820701669694118147 : Rat) / 753764745331250000000)
theorem q11EdgeS004G031082P07U_exact : q11EdgeS004G031082X - pinnedEdge 7 = q11EdgeS004G031082P07U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (798348728301682780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 32 - (36 : Int) * 6386789826413462245000) * (798348728301682780625 : Int) = (579820701669694118147 : Int) * 6386789826413462245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G031082X - pinnedEdge 7) = N3.frac (579820701669694118147) (798348728301682780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082P07U = N3.frac (579820701669694118147) (798348728301682780625) := rfl
  have hInt9 : (798348728301682780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798348728301682780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (579820701669694118147 : Int) * 798348728301682780625 = (579820701669694118147 : Int) * 798348728301682780625 := rfl
  have hBridge12 : (q11EdgeS004G031082X - pinnedEdge 7) = q11EdgeS004G031082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082P07LogArgument_exact : q11EdgeS004G031082P07U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082P07LogArgument := by
  have hBridge1 : q11EdgeS004G031082P07U = N3.frac (579820701669694118147) (798348728301682780625) := rfl
  have hInt2 : (798348728301682780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (798348728301682780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (637360691980914112433956090125631875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (579820701669694118147 : Int) * (579820701669694118147 : Int) * (637360691980914112433956090125631875390625 : Int) = (336192046084736427527630933974687994713609 : Int) * 798348728301682780625 * 798348728301682780625 := rfl
  have hBridge6 : (q11EdgeS004G031082P07U * q11EdgeS004G031082P07U) = N3.frac (336192046084736427527630933974687994713609) (637360691980914112433956090125631875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07U ^ 2) = (q11EdgeS004G031082P07U * q11EdgeS004G031082P07U) := pow_two q11EdgeS004G031082P07U
  have hBridge8 : (q11EdgeS004G031082P07U ^ 2) = N3.frac (336192046084736427527630933974687994713609) (637360691980914112433956090125631875390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt10 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206023592530000000 : Int) * (1206023592530000000 : Int) * (1631643371471140127830927590721617601 : Int) = (1454492905738967471800900000000000000 : Int) * 1277357965282692449 * 1277357965282692449 := rfl
  have hBridge14 : (q11EdgeS004G031082Y * q11EdgeS004G031082Y) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G031082Y ^ 2) = (q11EdgeS004G031082Y * q11EdgeS004G031082Y) := pow_two q11EdgeS004G031082Y
  have hBridge16 : (q11EdgeS004G031082Y ^ 2) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := hBridge15.trans hBridge14
  have hInt17 : (637360691980914112433956090125631875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (637360691980914112433956090125631875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((336192046084736427527630933974687994713609 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 637360691980914112433956090125631875390625) * (637360691980914112433956090125631875390625 : Int) = (904353337389020596199857496474687994713609 : Int) * 637360691980914112433956090125631875390625 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082P07U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (904353337389020596199857496474687994713609) (637360691980914112433956090125631875390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082P07LogArgument = N3.frac (904353337389020596199857496474687994713609) (637360691980914112433956090125631875390625) := rfl
  have hInt23 : (637360691980914112433956090125631875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (637360691980914112433956090125631875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (904353337389020596199857496474687994713609 : Int) * 637360691980914112433956090125631875390625 = (904353337389020596199857496474687994713609 : Int) * 637360691980914112433956090125631875390625 := rfl
  have hBridge26 : ((q11EdgeS004G031082P07U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082P07AtanArgument_exact : q11EdgeS004G031082P07U / q11EdgeS004G031082Y = q11EdgeS004G031082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G031082P07U = N3.frac (579820701669694118147) (798348728301682780625) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (798348728301682780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (579820701669694118147 : Int) * 1277357965282692449 * (753764745331250000000 : Int) = (579820701669694118147 : Int) * 798348728301682780625 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082P07U / q11EdgeS004G031082Y) = N3.frac (579820701669694118147) (753764745331250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082P07AtanArgument = N3.frac (579820701669694118147) (753764745331250000000) := rfl
  have hInt10 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (579820701669694118147 : Int) * 753764745331250000000 = (579820701669694118147 : Int) * 753764745331250000000 := rfl
  have hBridge13 : (q11EdgeS004G031082P07U / q11EdgeS004G031082Y) = q11EdgeS004G031082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082P07LogK : Int := 1
def q11EdgeS004G031082P07LogDown : Rat := ((390025233195 : Rat) / 549755813888)
def q11EdgeS004G031082P07LogUp : Rat := ((780050466391 : Rat) / 1099511627776)
def q11EdgeS004G031082P07LogY : Rat := ((-159730580693 : Rat) / 939781047083)
theorem q11EdgeS004G031082P07LogK_exact : logRed q11EdgeS004G031082P07LogArgument = q11EdgeS004G031082P07LogK := by
  have hBridge1 : q11EdgeS004G031082P07LogArgument = N3.frac (904353337389020596199857496474687994713609) (637360691980914112433956090125631875390625) := rfl
  have hInt2 : (637360691980914112433956090125631875390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (179719124917956114285368610823444115585164 : Int) * 904353337389020596199857496474687994713609 + (-255004101221000437696290378382880877693451 : Int) * 637360691980914112433956090125631875390625 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082P07LogArgument.num = (904353337389020596199857496474687994713609 : Int) ∧ q11EdgeS004G031082P07LogArgument.den = (637360691980914112433956090125631875390625 : Nat) := N3.canonical hInt2 (179719124917956114285368610823444115585164) (-255004101221000437696290378382880877693451) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 904353337389020596199857496474687994713609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (904353337389020596199857496474687994713609 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 904353337389020596199857496474687994713609 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 637360691980914112433956090125631875390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (637360691980914112433956090125631875390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 637360691980914112433956090125631875390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (637360691980914112433956090125631875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1274721383961828224867912180251263750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (904353337389020596199857496474687994713609 : Int) * 1 * (1274721383961828224867912180251263750781250 : Int) = (904353337389020596199857496474687994713609 : Int) * 637360691980914112433956090125631875390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082P07LogArgument / pow2z (1 : Int)) = N3.frac (904353337389020596199857496474687994713609) (1274721383961828224867912180251263750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1274721383961828224867912180251263750781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274721383961828224867912180251263750781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (904353337389020596199857496474687994713609 : Int) * 3 ≤ (4 : Int) * 1274721383961828224867912180251263750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2385825523680251110872076231580991018984173 rfl
  have hBridge42 : (q11EdgeS004G031082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1274721383961828224867912180251263750781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274721383961828224867912180251263750781249 rfl
  have hInt45 : (2 : Int) * 1274721383961828224867912180251263750781250 ≤ (904353337389020596199857496474687994713609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163617244243405338863748128921536482578327 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G031082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 904353337389020596199857496474687994713609 : Int) - (Nat.log2 637360691980914112433956090125631875390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G031082P07LogDown_exact : rdn (q11EdgeS004G031082P07LogArgument / pow2z q11EdgeS004G031082P07LogK) = q11EdgeS004G031082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P07LogArgument = N3.frac (904353337389020596199857496474687994713609) (637360691980914112433956090125631875390625) := rfl
  have hInt10 : (637360691980914112433956090125631875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274721383961828224867912180251263750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (904353337389020596199857496474687994713609 : Int) * 1 * (1274721383961828224867912180251263750781250 : Int) = (904353337389020596199857496474687994713609 : Int) * 637360691980914112433956090125631875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P07LogArgument / pow2z q11EdgeS004G031082P07LogK) = N3.frac (904353337389020596199857496474687994713609) (1274721383961828224867912180251263750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1274721383961828224867912180251263750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (780050466390 : Int) * 1274721383961828224867912180251263750781250 ≤ (904353337389020596199857496474687994713609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 529784712814623417560342465470725162416084 rfl
  have hInt18 : (904353337389020596199857496474687994713609 : Int) * 1099511627776 < ((780050466390 : Int)+1) * 1274721383961828224867912180251263750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 744936671147204807307569714780538588365165 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082P07LogArgument / pow2z q11EdgeS004G031082P07LogK)) = N3.frac (780050466390) 1099511627776 := root129_rdn_cert (780050466390 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P07LogDown = N3.frac (390025233195) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (780050466390 : Int) * 549755813888 = (390025233195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082P07LogArgument / pow2z q11EdgeS004G031082P07LogK)) = q11EdgeS004G031082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P07LogUp_exact : rup (q11EdgeS004G031082P07LogArgument / pow2z q11EdgeS004G031082P07LogK) = q11EdgeS004G031082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P07LogArgument = N3.frac (904353337389020596199857496474687994713609) (637360691980914112433956090125631875390625) := rfl
  have hInt10 : (637360691980914112433956090125631875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274721383961828224867912180251263750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (904353337389020596199857496474687994713609 : Int) * 1 * (1274721383961828224867912180251263750781250 : Int) = (904353337389020596199857496474687994713609 : Int) * 637360691980914112433956090125631875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P07LogArgument / pow2z q11EdgeS004G031082P07LogK) = N3.frac (904353337389020596199857496474687994713609) (1274721383961828224867912180251263750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1274721383961828224867912180251263750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((780050466391 : Int)-1) * 1274721383961828224867912180251263750781250 < (904353337389020596199857496474687994713609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529784712814623417560342465470725162416083 rfl
  have hInt18 : (904353337389020596199857496474687994713609 : Int) * 1099511627776 ≤ (780050466391 : Int) * 1274721383961828224867912180251263750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 744936671147204807307569714780538588365166 rfl
  have hBridge19 : (rup (q11EdgeS004G031082P07LogArgument / pow2z q11EdgeS004G031082P07LogK)) = N3.frac (780050466391) 1099511627776 := root129_rup_cert (780050466391 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P07LogUp = N3.frac (780050466391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (780050466391 : Int) * 1099511627776 = (780050466391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082P07LogArgument / pow2z q11EdgeS004G031082P07LogK)) = q11EdgeS004G031082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P07LogY_exact : logCoordinate q11EdgeS004G031082P07LogDown = q11EdgeS004G031082P07LogY := by
  have hBridge1 : q11EdgeS004G031082P07LogDown = N3.frac (390025233195) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((390025233195 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-159730580693 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082P07LogDown - (1 : Rat)) = N3.frac (-159730580693) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((390025233195 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (939781047083 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082P07LogDown + (1 : Rat)) = N3.frac (939781047083) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-159730580693 : Int) * 549755813888 * (939781047083 : Int) = (-159730580693 : Int) * 549755813888 * (939781047083 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082P07LogDown - (1 : Rat)) / (q11EdgeS004G031082P07LogDown + (1 : Rat))) = N3.frac (-159730580693) (939781047083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082P07LogDown = ((q11EdgeS004G031082P07LogDown - (1 : Rat)) / (q11EdgeS004G031082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082P07LogDown = N3.frac (-159730580693) (939781047083) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt23 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-159730580693 : Int) * 939781047083 = (-159730580693 : Int) * 939781047083 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082P07LogDown = q11EdgeS004G031082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082P07LogH0 : Rat := ((1880205749184223167983734046275822447056827197131414903056674237903883704422589188362242071675772001534509708445875940909452 : Rat) / 1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785)
def q11EdgeS004G031082P07LogH1 : Rat := ((715178986268001169450111991031184645542920322059043340520810569089159620138929617499893650579342083 : Rat) / 2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065)
def q11EdgeS004G031082P07LogH2 : Rat := ((487489747173347770508297911864320208777663516530736076856196463216125298272 : Rat) / 2387059982181128981747992365942297295677445375609444113418712792247233313585)
def q11EdgeS004G031082P07LogH3 : Rat := ((78998249310307922238099509209256446397908708472639 : Rat) / 540555092821219379584221431647310207919529628124453)
def q11EdgeS004G031082P07LogH4 : Rat := ((9944697306697325350140020 : Rat) / 87435653229185566418080011)
def q11EdgeS004G031082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P07LogP1 : Rat := ((25513858408522984360249 : Rat) / 883188416456419862808889)
def q11EdgeS004G031082P07LogP2 : Rat := ((650956970890158992298256411888249055811342001 : Rat) / 780021778962798527538559064426133056160937414321)
def q11EdgeS004G031082P07LogP3 : Rat := ((16608423985332534565076293314831912476779807544511667400031128518249 : Rat) / 688906199763673587806058402869349868882379617780503351635992147834699369)
def q11EdgeS004G031082P07LogP4 : Rat := ((423744977950491301681835691901140485969542240773798688264691485773377378998393952586684001 : Rat) / 608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041)
def q11EdgeS004G031082P07LogP5 : Rat := ((10811369368751529101348132413291724789816063559285998097971936823528721884377723219251644417444947778979308676249 : Rat) / 537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449)
def q11EdgeS004G031082P07LogP6 : Rat := ((275839747276569030318019885726869462399066919168959197039550017671524377283232791230778324713141556784030838636909605749848378326026001 : Rat) / 474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161)
theorem q11EdgeS004G031082P07LogH6_exact : hsum (q11EdgeS004G031082P07LogY ^ 2) 6 0 = q11EdgeS004G031082P07LogH6 := by
  have hBridge1 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt2 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge6 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge8 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082P07LogH5_exact : hsum (q11EdgeS004G031082P07LogY ^ 2) 5 1 = q11EdgeS004G031082P07LogH5 := by
  have hBridge1 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt2 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge6 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge8 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25513858408522984360249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 883188416456419862808889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH6)) = q11EdgeS004G031082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 5 0 q11EdgeS004G031082P07LogH6 q11EdgeS004G031082P07LogH5 q11EdgeS004G031082P07LogH6_exact hBridge32
theorem q11EdgeS004G031082P07LogH4_exact : hsum (q11EdgeS004G031082P07LogY ^ 2) 4 2 = q11EdgeS004G031082P07LogH4 := by
  have hBridge1 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt2 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge6 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge8 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P07LogH4 = N3.frac (9944697306697325350140020) (87435653229185566418080011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9715072581020618490897779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25513858408522984360249 : Int) * (1 : Int) * (9715072581020618490897779 : Int) = (25513858408522984360249 : Int) * 883188416456419862808889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH5) = N3.frac (25513858408522984360249) (9715072581020618490897779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9715072581020618490897779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87435653229185566418080011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9715072581020618490897779 + (25513858408522984360249 : Int) * 9) * (87435653229185566418080011 : Int) = (9944697306697325350140020 : Int) * 9 * 9715072581020618490897779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH5)) = N3.frac (9944697306697325350140020) (87435653229185566418080011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87435653229185566418080011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87435653229185566418080011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9944697306697325350140020 : Int) * 87435653229185566418080011 = (9944697306697325350140020 : Int) * 87435653229185566418080011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH5)) = q11EdgeS004G031082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 4 1 q11EdgeS004G031082P07LogH5 q11EdgeS004G031082P07LogH4 q11EdgeS004G031082P07LogH5_exact hBridge32
theorem q11EdgeS004G031082P07LogH3_exact : hsum (q11EdgeS004G031082P07LogY ^ 2) 3 3 = q11EdgeS004G031082P07LogH3 := by
  have hBridge1 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt2 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge6 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge8 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P07LogH3 = N3.frac (78998249310307922238099509209256446397908708472639) (540555092821219379584221431647310207919529628124453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P07LogH4 = N3.frac (9944697306697325350140020) (87435653229185566418080011) := rfl
  have hInt19 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87435653229185566418080011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77222156117317054226317347378187172559932804017779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25513858408522984360249 : Int) * (9944697306697325350140020 : Int) * (77222156117317054226317347378187172559932804017779 : Int) = (253727598998695430254594547295610548282272064980 : Int) * 883188416456419862808889 * 87435653229185566418080011 := rfl
  have hBridge23 : ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH4) = N3.frac (253727598998695430254594547295610548282272064980) (77222156117317054226317347378187172559932804017779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77222156117317054226317347378187172559932804017779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (540555092821219379584221431647310207919529628124453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77222156117317054226317347378187172559932804017779 + (253727598998695430254594547295610548282272064980 : Int) * 7) * (540555092821219379584221431647310207919529628124453 : Int) = (78998249310307922238099509209256446397908708472639 : Int) * 7 * 77222156117317054226317347378187172559932804017779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH4)) = N3.frac (78998249310307922238099509209256446397908708472639) (540555092821219379584221431647310207919529628124453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (540555092821219379584221431647310207919529628124453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (540555092821219379584221431647310207919529628124453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78998249310307922238099509209256446397908708472639 : Int) * 540555092821219379584221431647310207919529628124453 = (78998249310307922238099509209256446397908708472639 : Int) * 540555092821219379584221431647310207919529628124453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH4)) = q11EdgeS004G031082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 3 2 q11EdgeS004G031082P07LogH4 q11EdgeS004G031082P07LogH3 q11EdgeS004G031082P07LogH4_exact hBridge32
theorem q11EdgeS004G031082P07LogH2_exact : hsum (q11EdgeS004G031082P07LogY ^ 2) 2 4 = q11EdgeS004G031082P07LogH2 := by
  have hBridge1 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt2 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge6 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge8 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P07LogH2 = N3.frac (487489747173347770508297911864320208777663516530736076856196463216125298272) (2387059982181128981747992365942297295677445375609444113418712792247233313585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P07LogH3 = N3.frac (78998249310307922238099509209256446397908708472639) (540555092821219379584221431647310207919529628124453) := rfl
  have hInt19 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (540555092821219379584221431647310207919529628124453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (477411996436225796349598473188459459135489075121888822683742558449446662717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25513858408522984360249 : Int) * (78998249310307922238099509209256446397908708472639 : Int) * (477411996436225796349598473188459459135489075121888822683742558449446662717 : Int) = (2015550147424394831739887735172149928434888281769450834490780953335727111 : Int) * 883188416456419862808889 * 540555092821219379584221431647310207919529628124453 := rfl
  have hBridge23 : ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH3) = N3.frac (2015550147424394831739887735172149928434888281769450834490780953335727111) (477411996436225796349598473188459459135489075121888822683742558449446662717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (477411996436225796349598473188459459135489075121888822683742558449446662717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2387059982181128981747992365942297295677445375609444113418712792247233313585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 477411996436225796349598473188459459135489075121888822683742558449446662717 + (2015550147424394831739887735172149928434888281769450834490780953335727111 : Int) * 5) * (2387059982181128981747992365942297295677445375609444113418712792247233313585 : Int) = (487489747173347770508297911864320208777663516530736076856196463216125298272 : Int) * 5 * 477411996436225796349598473188459459135489075121888822683742558449446662717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH3)) = N3.frac (487489747173347770508297911864320208777663516530736076856196463216125298272) (2387059982181128981747992365942297295677445375609444113418712792247233313585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2387059982181128981747992365942297295677445375609444113418712792247233313585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2387059982181128981747992365942297295677445375609444113418712792247233313585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (487489747173347770508297911864320208777663516530736076856196463216125298272 : Int) * 2387059982181128981747992365942297295677445375609444113418712792247233313585 = (487489747173347770508297911864320208777663516530736076856196463216125298272 : Int) * 2387059982181128981747992365942297295677445375609444113418712792247233313585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH3)) = q11EdgeS004G031082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 2 3 q11EdgeS004G031082P07LogH3 q11EdgeS004G031082P07LogH2 q11EdgeS004G031082P07LogH3_exact hBridge32
theorem q11EdgeS004G031082P07LogH1_exact : hsum (q11EdgeS004G031082P07LogY ^ 2) 1 5 = q11EdgeS004G031082P07LogH1 := by
  have hBridge1 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt2 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge6 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge8 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P07LogH1 = N3.frac (715178986268001169450111991031184645542920322059043340520810569089159620138929617499893650579342083) (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P07LogH2 = N3.frac (487489747173347770508297911864320208777663516530736076856196463216125298272) (2387059982181128981747992365942297295677445375609444113418712792247233313585) := rfl
  have hInt19 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2387059982181128981747992365942297295677445375609444113418712792247233313585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25513858408522984360249 : Int) * (487489747173347770508297911864320208777663516530736076856196463216125298272 : Int) * (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 : Int) = (12437744384987462761644591152251201766908569805109436113400216983026303164985116821113406225189728 : Int) * 883188416456419862808889 * 2387059982181128981747992365942297295677445375609444113418712792247233313585 := rfl
  have hBridge23 : ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH2) = N3.frac (12437744384987462761644591152251201766908569805109436113400216983026303164985116821113406225189728) (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 + (12437744384987462761644591152251201766908569805109436113400216983026303164985116821113406225189728 : Int) * 3) * (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 : Int) = (715178986268001169450111991031184645542920322059043340520810569089159620138929617499893650579342083 : Int) * 3 * 2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH2)) = N3.frac (715178986268001169450111991031184645542920322059043340520810569089159620138929617499893650579342083) (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (715178986268001169450111991031184645542920322059043340520810569089159620138929617499893650579342083 : Int) * 2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 = (715178986268001169450111991031184645542920322059043340520810569089159620138929617499893650579342083 : Int) * 2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH2)) = q11EdgeS004G031082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 1 4 q11EdgeS004G031082P07LogH2 q11EdgeS004G031082P07LogH1 q11EdgeS004G031082P07LogH2_exact hBridge32
theorem q11EdgeS004G031082P07LogH0_exact : hsum (q11EdgeS004G031082P07LogY ^ 2) 0 6 = q11EdgeS004G031082P07LogH0 := by
  have hBridge1 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt2 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge6 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge8 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P07LogH0 = N3.frac (1880205749184223167983734046275822447056827197131414903056674237903883704422589188362242071675772001534509708445875940909452) (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P07LogH1 = N3.frac (715178986268001169450111991031184645542920322059043340520810569089159620138929617499893650579342083) (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065) := rfl
  have hInt19 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25513858408522984360249 : Int) * (715178986268001169450111991031184645542920322059043340520810569089159620138929617499893650579342083 : Int) * (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 : Int) = (18246975392392785603125471506577461621636585111498046819886519660977960049881727308149287518447381231131558231493078058667 : Int) * 883188416456419862808889 * 2108223725649041120065402199636800331328035256761801713222231056318399950921833502036340733062457065 := rfl
  have hBridge23 : ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH1) = N3.frac (18246975392392785603125471506577461621636585111498046819886519660977960049881727308149287518447381231131558231493078058667) (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 + (18246975392392785603125471506577461621636585111498046819886519660977960049881727308149287518447381231131558231493078058667 : Int) * 1) * (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 : Int) = (1880205749184223167983734046275822447056827197131414903056674237903883704422589188362242071675772001534509708445875940909452 : Int) * 1 * 1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH1)) = N3.frac (1880205749184223167983734046275822447056827197131414903056674237903883704422589188362242071675772001534509708445875940909452) (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1880205749184223167983734046275822447056827197131414903056674237903883704422589188362242071675772001534509708445875940909452 : Int) * 1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 = (1880205749184223167983734046275822447056827197131414903056674237903883704422589188362242071675772001534509708445875940909452 : Int) * 1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P07LogY ^ 2) * q11EdgeS004G031082P07LogH1)) = q11EdgeS004G031082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 0 5 q11EdgeS004G031082P07LogH1 q11EdgeS004G031082P07LogH0 q11EdgeS004G031082P07LogH1_exact hBridge32
theorem q11EdgeS004G031082P07LogP0_exact : (q11EdgeS004G031082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P07LogP0 := by
  have hBridge1 : q11EdgeS004G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082P07LogP1_exact : (q11EdgeS004G031082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P07LogP1 := by
  have hBridge1 : q11EdgeS004G031082P07LogP1 = N3.frac (25513858408522984360249) (883188416456419862808889) := rfl
  have hBridge2 : q11EdgeS004G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt4 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge8 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge10 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25513858408522984360249 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 1 * 883188416456419862808889 := rfl
  have hBridge15 : (q11EdgeS004G031082P07LogP0 * (q11EdgeS004G031082P07LogY ^ 2)) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25513858408522984360249 : Int) * 883188416456419862808889 = (25513858408522984360249 : Int) * 883188416456419862808889 := rfl
  have hBridge19 : (q11EdgeS004G031082P07LogP0 * (q11EdgeS004G031082P07LogY ^ 2)) = q11EdgeS004G031082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 0 q11EdgeS004G031082P07LogP0 q11EdgeS004G031082P07LogP1 q11EdgeS004G031082P07LogP0_exact hBridge19
theorem q11EdgeS004G031082P07LogP2_exact : (q11EdgeS004G031082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P07LogP2 := by
  have hBridge1 : q11EdgeS004G031082P07LogP2 = N3.frac (650956970890158992298256411888249055811342001) (780021778962798527538559064426133056160937414321) := rfl
  have hBridge2 : q11EdgeS004G031082P07LogP1 = N3.frac (25513858408522984360249) (883188416456419862808889) := rfl
  have hBridge3 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt4 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge8 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge10 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge9.trans hBridge8
  have hInt11 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (780021778962798527538559064426133056160937414321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25513858408522984360249 : Int) * (25513858408522984360249 : Int) * (780021778962798527538559064426133056160937414321 : Int) = (650956970890158992298256411888249055811342001 : Int) * 883188416456419862808889 * 883188416456419862808889 := rfl
  have hBridge15 : (q11EdgeS004G031082P07LogP1 * (q11EdgeS004G031082P07LogY ^ 2)) = N3.frac (650956970890158992298256411888249055811342001) (780021778962798527538559064426133056160937414321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (780021778962798527538559064426133056160937414321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (780021778962798527538559064426133056160937414321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (650956970890158992298256411888249055811342001 : Int) * 780021778962798527538559064426133056160937414321 = (650956970890158992298256411888249055811342001 : Int) * 780021778962798527538559064426133056160937414321 := rfl
  have hBridge19 : (q11EdgeS004G031082P07LogP1 * (q11EdgeS004G031082P07LogY ^ 2)) = q11EdgeS004G031082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 1 q11EdgeS004G031082P07LogP1 q11EdgeS004G031082P07LogP2 q11EdgeS004G031082P07LogP1_exact hBridge19
theorem q11EdgeS004G031082P07LogP3_exact : (q11EdgeS004G031082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P07LogP3 := by
  have hBridge1 : q11EdgeS004G031082P07LogP3 = N3.frac (16608423985332534565076293314831912476779807544511667400031128518249) (688906199763673587806058402869349868882379617780503351635992147834699369) := rfl
  have hBridge2 : q11EdgeS004G031082P07LogP2 = N3.frac (650956970890158992298256411888249055811342001) (780021778962798527538559064426133056160937414321) := rfl
  have hBridge3 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt4 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge8 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge10 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge9.trans hBridge8
  have hInt11 : (780021778962798527538559064426133056160937414321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (688906199763673587806058402869349868882379617780503351635992147834699369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (650956970890158992298256411888249055811342001 : Int) * (25513858408522984360249 : Int) * (688906199763673587806058402869349868882379617780503351635992147834699369 : Int) = (16608423985332534565076293314831912476779807544511667400031128518249 : Int) * 780021778962798527538559064426133056160937414321 * 883188416456419862808889 := rfl
  have hBridge15 : (q11EdgeS004G031082P07LogP2 * (q11EdgeS004G031082P07LogY ^ 2)) = N3.frac (16608423985332534565076293314831912476779807544511667400031128518249) (688906199763673587806058402869349868882379617780503351635992147834699369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688906199763673587806058402869349868882379617780503351635992147834699369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (688906199763673587806058402869349868882379617780503351635992147834699369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16608423985332534565076293314831912476779807544511667400031128518249 : Int) * 688906199763673587806058402869349868882379617780503351635992147834699369 = (16608423985332534565076293314831912476779807544511667400031128518249 : Int) * 688906199763673587806058402869349868882379617780503351635992147834699369 := rfl
  have hBridge19 : (q11EdgeS004G031082P07LogP2 * (q11EdgeS004G031082P07LogY ^ 2)) = q11EdgeS004G031082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 2 q11EdgeS004G031082P07LogP2 q11EdgeS004G031082P07LogP3 q11EdgeS004G031082P07LogP2_exact hBridge19
theorem q11EdgeS004G031082P07LogP4_exact : (q11EdgeS004G031082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P07LogP4 := by
  have hBridge1 : q11EdgeS004G031082P07LogP4 = N3.frac (423744977950491301681835691901140485969542240773798688264691485773377378998393952586684001) (608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041) := rfl
  have hBridge2 : q11EdgeS004G031082P07LogP3 = N3.frac (16608423985332534565076293314831912476779807544511667400031128518249) (688906199763673587806058402869349868882379617780503351635992147834699369) := rfl
  have hBridge3 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt4 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge8 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge10 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge9.trans hBridge8
  have hInt11 : (688906199763673587806058402869349868882379617780503351635992147834699369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16608423985332534565076293314831912476779807544511667400031128518249 : Int) * (25513858408522984360249 : Int) * (608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041 : Int) = (423744977950491301681835691901140485969542240773798688264691485773377378998393952586684001 : Int) * 688906199763673587806058402869349868882379617780503351635992147834699369 * 883188416456419862808889 := rfl
  have hBridge15 : (q11EdgeS004G031082P07LogP3 * (q11EdgeS004G031082P07LogY ^ 2)) = N3.frac (423744977950491301681835691901140485969542240773798688264691485773377378998393952586684001) (608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (423744977950491301681835691901140485969542240773798688264691485773377378998393952586684001 : Int) * 608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041 = (423744977950491301681835691901140485969542240773798688264691485773377378998393952586684001 : Int) * 608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041 := rfl
  have hBridge19 : (q11EdgeS004G031082P07LogP3 * (q11EdgeS004G031082P07LogY ^ 2)) = q11EdgeS004G031082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 3 q11EdgeS004G031082P07LogP3 q11EdgeS004G031082P07LogP4 q11EdgeS004G031082P07LogP3_exact hBridge19
theorem q11EdgeS004G031082P07LogP5_exact : (q11EdgeS004G031082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P07LogP5 := by
  have hBridge1 : q11EdgeS004G031082P07LogP5 = N3.frac (10811369368751529101348132413291724789816063559285998097971936823528721884377723219251644417444947778979308676249) (537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449) := rfl
  have hBridge2 : q11EdgeS004G031082P07LogP4 = N3.frac (423744977950491301681835691901140485969542240773798688264691485773377378998393952586684001) (608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041) := rfl
  have hBridge3 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt4 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge8 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge10 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge9.trans hBridge8
  have hInt11 : (608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (423744977950491301681835691901140485969542240773798688264691485773377378998393952586684001 : Int) * (25513858408522984360249 : Int) * (537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449 : Int) = (10811369368751529101348132413291724789816063559285998097971936823528721884377723219251644417444947778979308676249 : Int) * 608433975656288923539798614613795189416460391561847536283472166325656551492592641280329215891041 * 883188416456419862808889 := rfl
  have hBridge15 : (q11EdgeS004G031082P07LogP4 * (q11EdgeS004G031082P07LogY ^ 2)) = N3.frac (10811369368751529101348132413291724789816063559285998097971936823528721884377723219251644417444947778979308676249) (537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10811369368751529101348132413291724789816063559285998097971936823528721884377723219251644417444947778979308676249 : Int) * 537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449 = (10811369368751529101348132413291724789816063559285998097971936823528721884377723219251644417444947778979308676249 : Int) * 537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449 := rfl
  have hBridge19 : (q11EdgeS004G031082P07LogP4 * (q11EdgeS004G031082P07LogY ^ 2)) = q11EdgeS004G031082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 4 q11EdgeS004G031082P07LogP4 q11EdgeS004G031082P07LogP5 q11EdgeS004G031082P07LogP4_exact hBridge19
theorem q11EdgeS004G031082P07LogP6_exact : (q11EdgeS004G031082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P07LogP6 := by
  have hBridge1 : q11EdgeS004G031082P07LogP6 = N3.frac (275839747276569030318019885726869462399066919168959197039550017671524377283232791230778324713141556784030838636909605749848378326026001) (474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161) := rfl
  have hBridge2 : q11EdgeS004G031082P07LogP5 = N3.frac (10811369368751529101348132413291724789816063559285998097971936823528721884377723219251644417444947778979308676249) (537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449) := rfl
  have hBridge3 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hInt4 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge8 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge10 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge9.trans hBridge8
  have hInt11 : (537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10811369368751529101348132413291724789816063559285998097971936823528721884377723219251644417444947778979308676249 : Int) * (25513858408522984360249 : Int) * (474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161 : Int) = (275839747276569030318019885726869462399066919168959197039550017671524377283232791230778324713141556784030838636909605749848378326026001 : Int) * 537361839478161726516770151448555551352147362776310781020717956202858800684764058024269201777005662425217359369230263449 * 883188416456419862808889 := rfl
  have hBridge15 : (q11EdgeS004G031082P07LogP5 * (q11EdgeS004G031082P07LogY ^ 2)) = N3.frac (275839747276569030318019885726869462399066919168959197039550017671524377283232791230778324713141556784030838636909605749848378326026001) (474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275839747276569030318019885726869462399066919168959197039550017671524377283232791230778324713141556784030838636909605749848378326026001 : Int) * 474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161 = (275839747276569030318019885726869462399066919168959197039550017671524377283232791230778324713141556784030838636909605749848378326026001 : Int) * 474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161 := rfl
  have hBridge19 : (q11EdgeS004G031082P07LogP5 * (q11EdgeS004G031082P07LogY ^ 2)) = q11EdgeS004G031082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07LogY ^ 2) 5 q11EdgeS004G031082P07LogP5 q11EdgeS004G031082P07LogP6 q11EdgeS004G031082P07LogP5_exact hBridge19
def q11EdgeS004G031082P07LogPositive : QI := ⟨((384701980483 : Rat) / 1099511627776), ((384701980933 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082P07LogPositive_exact : logPos q11EdgeS004G031082P07LogArgument q11EdgeS004G031082P07LogK = q11EdgeS004G031082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082P07LogArgument q11EdgeS004G031082P07LogK q11EdgeS004G031082P07LogDown q11EdgeS004G031082P07LogUp q11EdgeS004G031082P07LogY q11EdgeS004G031082P07LogH0 q11EdgeS004G031082P07LogP6 q11EdgeS004G031082P07LogPositive
    q11EdgeS004G031082P07LogDown_exact q11EdgeS004G031082P07LogUp_exact q11EdgeS004G031082P07LogY_exact q11EdgeS004G031082P07LogH0_exact q11EdgeS004G031082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P07LogDown = N3.frac (390025233195) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G031082P07LogUp = N3.frac (780050466391) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082P07LogY = N3.frac (-159730580693) (939781047083) := rfl
  have hBridge7 : q11EdgeS004G031082P07LogH0 = N3.frac (1880205749184223167983734046275822447056827197131414903056674237903883704422589188362242071675772001534509708445875940909452) (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785) := rfl
  have hBridge8 : q11EdgeS004G031082P07LogP6 = N3.frac (275839747276569030318019885726869462399066919168959197039550017671524377283232791230778324713141556784030838636909605749848378326026001) (474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (390025233195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390025233194 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (939781047083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939781047082 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-159730580693 : Int) * 1 < (0 : Int) * 939781047083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159730580692 rfl
  have hBridge16 : q11EdgeS004G031082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082P07LogY) = N3.frac (159730580693) (939781047083) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-159730580693) (939781047083))
  have hInt18 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-159730580693 : Int) * (1880205749184223167983734046275822447056827197131414903056674237903883704422589188362242071675772001534509708445875940909452 : Int) * (1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 : Int) = (-300326356139513077656145925190111653514551256967956486297956876709720575227360143323684483744206389424178122809105890602504522492410236 : Int) * 939781047083 * 1861958773791830382380608574769244985435190612019916856236787718242905744372707461054092784157324620303378150214382862850785 := rfl
  have hBridge22 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0) = N3.frac (-300326356139513077656145925190111653514551256967956486297956876709720575227360143323684483744206389424178122809105890602504522492410236) (1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-300326356139513077656145925190111653514551256967956486297956876709720575227360143323684483744206389424178122809105890602504522492410236 : Int) * (1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 : Int) = (-600652712279026155312291850380223307029102513935912972595913753419441150454720286647368967488412778848356245618211781205009044984820472 : Int) * 1 * 1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) = N3.frac (-600652712279026155312291850380223307029102513935912972595913753419441150454720286647368967488412778848356245618211781205009044984820472) (1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (446012333699956460387150223751943703045210491085854224602846429655168995968316367197796223137037156430297659503613355186491872644323236531326445742201414363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159730580693 : Int) * (275839747276569030318019885726869462399066919168959197039550017671524377283232791230778324713141556784030838636909605749848378326026001 : Int) * (446012333699956460387150223751943703045210491085854224602846429655168995968316367197796223137037156430297659503613355186491872644323236531326445742201414363 : Int) = (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693 : Int) * 939781047083 * 474591752072826538887526235698046616897002203411538945113125586592915798908534868429186175168113072077462607650549861271565135276433522608998161 := rfl
  have hBridge32 : ((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) = N3.frac (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693) (446012333699956460387150223751943703045210491085854224602846429655168995968316367197796223137037156430297659503613355186491872644323236531326445742201414363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (939781047083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-159730580693 : Int) * (-159730580693 : Int) * (883188416456419862808889 : Int) = (25513858408522984360249 : Int) * 939781047083 * 939781047083 := rfl
  have hBridge37 : (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) = N3.frac (25513858408522984360249) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082P07LogY ^ 2) = (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogY) := pow_two q11EdgeS004G031082P07LogY
  have hBridge39 : (q11EdgeS004G031082P07LogY ^ 2) = N3.frac (25513858408522984360249) (883188416456419862808889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 883188416456419862808889 - (25513858408522984360249 : Int) * 1) * (883188416456419862808889 : Int) = (857674558047896878448640 : Int) * 1 * 883188416456419862808889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2)) = N3.frac (857674558047896878448640) (883188416456419862808889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (446012333699956460387150223751943703045210491085854224602846429655168995968316367197796223137037156430297659503613355186491872644323236531326445742201414363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (883188416456419862808889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (433127772129127588083898173787041061092750088517926438678118059827366245607733685414267439436732567514946816761451315645529893094800961768545689482957946880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (857674558047896878448640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693 : Int) * 883188416456419862808889 * (433127772129127588083898173787041061092750088517926438678118059827366245607733685414267439436732567514946816761451315645529893094800961768545689482957946880 : Int) = (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693 : Int) * 446012333699956460387150223751943703045210491085854224602846429655168995968316367197796223137037156430297659503613355186491872644323236531326445742201414363 * (857674558047896878448640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))) = N3.frac (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693) (433127772129127588083898173787041061092750088517926438678118059827366245607733685414267439436732567514946816761451315645529893094800961768545689482957946880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (433127772129127588083898173787041061092750088517926438678118059827366245607733685414267439436732567514946816761451315645529893094800961768545689482957946880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (216563886064563794041949086893520530546375044258963219339059029913683122803866842707133719718366283757473408380725657822764946547400480884272844741478973440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693 : Int) * (216563886064563794041949086893520530546375044258963219339059029913683122803866842707133719718366283757473408380725657822764946547400480884272844741478973440 : Int) = (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693 : Int) * 1 * 433127772129127588083898173787041061092750088517926438678118059827366245607733685414267439436732567514946816761451315645529893094800961768545689482957946880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2)))) = N3.frac (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693) (216563886064563794041949086893520530546375044258963219339059029913683122803866842707133719718366283757473408380725657822764946547400480884272844741478973440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G031082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G031082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((780050466391 : Int) * 549755813888 - (390025233195 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G031082P07LogUp - q11EdgeS004G031082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (780050466390 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (390025233195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (780050466390 : Int) = (1 : Int) * 1099511627776 * (390025233195 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082P07LogUp - q11EdgeS004G031082P07LogDown) / q11EdgeS004G031082P07LogDown) = N3.frac (1) (780050466390) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (216563886064563794041949086893520530546375044258963219339059029913683122803866842707133719718366283757473408380725657822764946547400480884272844741478973440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-600652712279026155312291850380223307029102513935912972595913753419441150454720286647368967488412778848356245618211781205009044984820472 : Int) * 216563886064563794041949086893520530546375044258963219339059029913683122803866842707133719718366283757473408380725657822764946547400480884272844741478973440 - (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693 : Int) * 1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155) * (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 : Int) = (-17172151661650680614730403304744240357391051430710894875707981028919859673622605212374598727102312924847644216376825381552127969066875460455802555182340050019 : Int) * 1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 * 216563886064563794041949086893520530546375044258963219339059029913683122803866842707133719718366283757473408380725657822764946547400480884272844741478973440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))))) = N3.frac (-17172151661650680614730403304744240357391051430710894875707981028919859673622605212374598727102312924847644216376825381552127969066875460455802555182340050019) (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17172151661650680614730403304744240357391051430710894875707981028919859673622605212374598727102312924847644216376825381552127969066875460455802555182340050019 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640) * (4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 : Int) = (1669255047210724880248819930221691653219534385107187472679470746724441053348649832247598920899498951938084869147991525659832445365347735303980805175006950119910463951200013 : Int) * 50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))))) + ((q11EdgeS004G031082P07LogK : Rat) * L2.lo)) = N3.frac (1669255047210724880248819930221691653219534385107187472679470746724441053348649832247598920899498951938084869147991525659832445365347735303980805175006950119910463951200013) (4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (216563886064563794041949086893520530546375044258963219339059029913683122803866842707133719718366283757473408380725657822764946547400480884272844741478973440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-600652712279026155312291850380223307029102513935912972595913753419441150454720286647368967488412778848356245618211781205009044984820472 : Int) * 216563886064563794041949086893520530546375044258963219339059029913683122803866842707133719718366283757473408380725657822764946547400480884272844741478973440 + (44060043010696736485397238809074361622011687900224345523550330810091000513955991475591459980787813513423279444693351909372973166720488414746598693 : Int) * 1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155) * (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 : Int) = (-17172151641294940743788511048490716027598696361341495065804333397039606839360562974926930665379058413723674373175270278103799386936561857430936907569411453853 : Int) * 1749833566059465095024780600631409347517630517799769068804809940834712341383058552757061759598005245472644119130576387776561909688510155 * 216563886064563794041949086893520530546375044258963219339059029913683122803866842707133719718366283757473408380725657822764946547400480884272844741478973440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))))) = N3.frac (-17172151641294940743788511048490716027598696361341495065804333397039606839360562974926930665379058413723674373175270278103799386936561857430936907569411453853) (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (780050466390 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17172151641294940743788511048490716027598696361341495065804333397039606839360562974926930665379058413723674373175270278103799386936561857430936907569411453853 : Int) * 780050466390 + (1 : Int) * 50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640) * (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 : Int) = (-17172151641230808665370006872069297659690112765838758665954848136010324428665046947638970568162677222124522188546863165106998930069317931607521810714466251677 : Int) * 50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 * 780050466390 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))))) + ((q11EdgeS004G031082P07LogUp - q11EdgeS004G031082P07LogDown) / q11EdgeS004G031082P07LogDown)) = N3.frac (-17172151641230808665370006872069297659690112765838758665954848136010324428665046947638970568162677222124522188546863165106998930069317931607521810714466251677) (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17172151641230808665370006872069297659690112765838758665954848136010324428665046947638970568162677222124522188546863165106998930069317931607521810714466251677 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640) * (4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 : Int) = (1669255049158115622494534374416090240839757325928314358313830633669531895464517532885958845245214373937870284519400448617548948158994085764542504767628115340768754350301427 : Int) * 50026257680914236423690239072403242556212635223820503667322635910060801367693240665347889254942611547976357335947626957058702652449511084267027135281642864640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))))) + ((q11EdgeS004G031082P07LogUp - q11EdgeS004G031082P07LogDown) / q11EdgeS004G031082P07LogDown)) + ((q11EdgeS004G031082P07LogK : Rat) * L2.hi)) = N3.frac (1669255049158115622494534374416090240839757325928314358313830633669531895464517532885958845245214373937870284519400448617548948158994085764542504767628115340768754350301427) (4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (384701980483 : Int) * 4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 ≤ (1669255047210724880248819930221691653219534385107187472679470746724441053348649832247598920899498951938084869147991525659832445365347735303980805175006950119910463951200013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2577370846673955418013260174821655455579294290287224220783765417568284761394224165508515379085118595720238134714888029210138395354586898245040057284280606359294922182361088 rfl
  have hInt115 : (1669255047210724880248819930221691653219534385107187472679470746724441053348649832247598920899498951938084869147991525659832445365347735303980805175006950119910463951200013 : Int) * 1099511627776 < ((384701980483 : Int)+1) * 4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193504862946924367876388174215824188834905083322366659354883179201124548726667468988925841669753873988810836074795022572345912168140217792998876973383393640705077817638911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))))) + ((q11EdgeS004G031082P07LogK : Rat) * L2.lo))) = N3.frac (384701980483) 1099511627776 := root129_rdn_cert (384701980483 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((384701980933 : Int)-1) * 4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 < (1669255049158115622494534374416090240839757325928314358313830633669531895464517532885958845245214373937870284519400448617548948158994085764542504767628115340768754350301427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632942149397269849819455512659982871858715614053348689326709215111816044659275000479182674398202874079366741917046185454834543024073407529572026088882030899803317025636351 rfl
  have hInt119 : (1669255049158115622494534374416090240839757325928314358313830633669531895464517532885958845245214373937870284519400448617548948158994085764542504767628115340768754350301427 : Int) * 1099511627776 ≤ (384701980933 : Int) * 4770875709620879785889648349037479644414199373609590880138648596769409310120891634497441220754872469709048970789683051782484307522727116038038934257664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3137933560223609936070192836377496772555483759556242190811939381657593265461616634018258546356669595629682228872636866327649764498653708508466908168781969100196682974363648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))))) + ((q11EdgeS004G031082P07LogUp - q11EdgeS004G031082P07LogDown) / q11EdgeS004G031082P07LogDown)) + ((q11EdgeS004G031082P07LogK : Rat) * L2.hi))) = N3.frac (384701980933) 1099511627776 := root129_rup_cert (384701980933 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082P07LogPositive.lo = N3.frac (384701980483) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G031082P07LogPositive.hi = N3.frac (384701980933) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (384701980483 : Int) * 1099511627776 = (384701980483 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))))) + ((q11EdgeS004G031082P07LogK : Rat) * L2.lo))) = q11EdgeS004G031082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (384701980933 : Int) * 1099511627776 = (384701980933 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082P07LogY * q11EdgeS004G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P07LogY) * q11EdgeS004G031082P07LogP6) / ((1 : Rat) - (q11EdgeS004G031082P07LogY ^ 2))))) + ((q11EdgeS004G031082P07LogUp - q11EdgeS004G031082P07LogDown) / q11EdgeS004G031082P07LogDown)) + ((q11EdgeS004G031082P07LogK : Rat) * L2.hi))) = q11EdgeS004G031082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082P07LogValue : QI := ⟨((384701980483 : Rat) / 1099511627776), ((384701980933 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082P07LogValue_exact : logI q11EdgeS004G031082P07LogArgument = q11EdgeS004G031082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082P07LogArgument q11EdgeS004G031082P07LogK q11EdgeS004G031082P07LogPositive q11EdgeS004G031082P07LogValue q11EdgeS004G031082P07LogK_exact q11EdgeS004G031082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P07LogArgument = N3.frac (904353337389020596199857496474687994713609) (637360691980914112433956090125631875390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637360691980914112433956090125631875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637360691980914112433956090125631875390624 rfl
  have hInt7 : (0 : Int) * 637360691980914112433956090125631875390625 < (904353337389020596199857496474687994713609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 904353337389020596199857496474687994713608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P07LogPositive.lo = N3.frac (384701980483) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082P07LogPositive.hi = N3.frac (384701980933) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G031082P07LogValue.lo = N3.frac (384701980483) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082P07LogValue.hi = N3.frac (384701980933) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (384701980483 : Int) * 1099511627776 = (384701980483 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082P07LogPositive.lo = q11EdgeS004G031082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (384701980933 : Int) * 1099511627776 = (384701980933 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G031082P07LogPositive.hi = q11EdgeS004G031082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082P07AtanMagnitude : Rat := ((579820701669694118147 : Rat) / 753764745331250000000)
def q11EdgeS004G031082P07AtanReduced : Rat := ((579820701669694118147 : Rat) / 753764745331250000000)
def q11EdgeS004G031082P07AtanRatio : Rat := ((57988570685026472588 : Rat) / 4754521086334082354441)
def q11EdgeS004G031082P07AtanDown : Rat := ((13410206115 : Rat) / 1099511627776)
def q11EdgeS004G031082P07AtanUp : Rat := ((3352551529 : Rat) / 274877906944)
def q11EdgeS004G031082P07AtanIndex : Nat := 3
theorem q11EdgeS004G031082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082P07AtanArgument = q11EdgeS004G031082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082P07AtanArgument = N3.frac (579820701669694118147) (753764745331250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (753764745331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753764745331249999999 rfl
  have hInt5 : (0 : Int) * 753764745331250000000 ≤ (579820701669694118147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579820701669694118147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P07AtanMagnitude = N3.frac (579820701669694118147) (753764745331250000000) := rfl
  have hInt8 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (579820701669694118147 : Int) * 753764745331250000000 = (579820701669694118147 : Int) * 753764745331250000000 := rfl
  have hBridge11 : q11EdgeS004G031082P07AtanArgument = q11EdgeS004G031082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082P07AtanMagnitude = q11EdgeS004G031082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G031082P07AtanMagnitude = N3.frac (579820701669694118147) (753764745331250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (753764745331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753764745331249999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (579820701669694118147 : Int) * 1 ≤ (1 : Int) * 753764745331250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173944043661555881853 rfl
  have hBridge6 : q11EdgeS004G031082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P07AtanReduced = N3.frac (579820701669694118147) (753764745331250000000) := rfl
  have hInt8 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (579820701669694118147 : Int) * 753764745331250000000 = (579820701669694118147 : Int) * 753764745331250000000 := rfl
  have hBridge11 : q11EdgeS004G031082P07AtanMagnitude = q11EdgeS004G031082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P07AtanIndex_exact : atIdx q11EdgeS004G031082P07AtanReduced = q11EdgeS004G031082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G031082P07AtanReduced = N3.frac (579820701669694118147) (753764745331250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (753764745331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753764745331249999999 rfl
  have hInt12 : (1 : Int) * 753764745331250000000 ≤ (579820701669694118147 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3884800868026302945176 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (753764745331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753764745331249999999 rfl
  have hInt24 : (3 : Int) * 753764745331250000000 ≤ (579820701669694118147 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2377271377363802945176 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (753764745331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753764745331249999999 rfl
  have hInt36 : (5 : Int) * 753764745331250000000 ≤ (579820701669694118147 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 869741886701302945176 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G031082P07AtanIndex]
theorem q11EdgeS004G031082P07AtanRatio_exact : (q11EdgeS004G031082P07AtanReduced - (q11EdgeS004G031082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082P07AtanReduced * ((q11EdgeS004G031082P07AtanIndex : Rat) / 4)) = q11EdgeS004G031082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G031082P07AtanReduced = N3.frac (579820701669694118147) (753764745331250000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G031082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G031082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((579820701669694118147 : Int) * 4 - (3 : Int) * 753764745331250000000) * (753764745331250000000 : Int) = (14497142671256618147 : Int) * 753764745331250000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082P07AtanReduced - ((q11EdgeS004G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (14497142671256618147) (753764745331250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (579820701669694118147 : Int) * (3 : Int) * (3015058981325000000000 : Int) = (1739462105009082354441 : Int) * 753764745331250000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082P07AtanReduced * ((q11EdgeS004G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1739462105009082354441) (3015058981325000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3015058981325000000000 + (1739462105009082354441 : Int) * 1) * (3015058981325000000000 : Int) = (4754521086334082354441 : Int) * 1 * 3015058981325000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082P07AtanReduced * ((q11EdgeS004G031082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4754521086334082354441) (3015058981325000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (753764745331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4754521086334082354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4754521086334082354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14497142671256618147 : Int) * 3015058981325000000000 * (4754521086334082354441 : Int) = (57988570685026472588 : Int) * 753764745331250000000 * (4754521086334082354441 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P07AtanReduced - ((q11EdgeS004G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P07AtanReduced * ((q11EdgeS004G031082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57988570685026472588) (4754521086334082354441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082P07AtanRatio = N3.frac (57988570685026472588) (4754521086334082354441) := rfl
  have hInt35 : (4754521086334082354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4754521086334082354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57988570685026472588 : Int) * 4754521086334082354441 = (57988570685026472588 : Int) * 4754521086334082354441 := rfl
  have hBridge38 : ((q11EdgeS004G031082P07AtanReduced - ((q11EdgeS004G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P07AtanReduced * ((q11EdgeS004G031082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082P07AtanDown_exact : rdn q11EdgeS004G031082P07AtanRatio = q11EdgeS004G031082P07AtanDown := by
  have hBridge1 : q11EdgeS004G031082P07AtanRatio = N3.frac (57988570685026472588) (4754521086334082354441) := rfl
  have hInt2 : 0 < (4754521086334082354441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13410206115 : Int) * 4754521086334082354441 ≤ (57988570685026472588 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 443338142445027797573 rfl
  have hInt4 : (57988570685026472588 : Int) * 1099511627776 < ((13410206115 : Int)+1) * 4754521086334082354441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4311182943889054556867 rfl
  have hBridge5 : (rdn q11EdgeS004G031082P07AtanRatio) = N3.frac (13410206115) 1099511627776 := root129_rdn_cert (13410206115 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13410206115 : Int) * 1099511627776 = (13410206115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082P07AtanRatio) = q11EdgeS004G031082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082P07AtanUp_exact : rup q11EdgeS004G031082P07AtanRatio = q11EdgeS004G031082P07AtanUp := by
  have hBridge1 : q11EdgeS004G031082P07AtanRatio = N3.frac (57988570685026472588) (4754521086334082354441) := rfl
  have hInt2 : 0 < (4754521086334082354441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13410206116 : Int)-1) * 4754521086334082354441 < (57988570685026472588 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443338142445027797572 rfl
  have hInt4 : (57988570685026472588 : Int) * 1099511627776 ≤ (13410206116 : Int) * 4754521086334082354441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4311182943889054556868 rfl
  have hBridge5 : (rup q11EdgeS004G031082P07AtanRatio) = N3.frac (13410206116) 1099511627776 := root129_rup_cert (13410206116 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P07AtanUp = N3.frac (3352551529) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13410206116 : Int) * 274877906944 = (3352551529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082P07AtanRatio) = q11EdgeS004G031082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082P07AtanH0 : Rat := ((198823382353570207600583247821608551447460512787411757693972106649705013353218659559771093245366831792375014267920074246177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G031082P07AtanH1 : Rat := ((164456323805954601008401861161442964276748839817598593229972313700283067339518294107056732882306357 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G031082P07AtanH2 : Rat := ((136032770167406169327736694438653448566891383530946545797824543534413257877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G031082P07AtanH3 : Rat := ((16074658212049100067929760215759525137987356784311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G031082P07AtanH4 : Rat := ((13296565513108499871228911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P07AtanP1 : Rat := ((179833628046783393225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082P07AtanP2 : Rat := ((32340133776468838669793426481644975900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082P07AtanP3 : Rat := ((5815843588540713482349291826193523224792886369904587898265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082P07AtanP4 : Rat := ((1045884252679900628777182415101932727921854256465347727815991392813637029875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082P07AtanP5 : Rat := ((188085159676425267013440968495590228107392848695270982926064609923225270730851704322018972359853515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082P07AtanP6 : Rat := ((33824036646370123822824931157411122911354063922141254472784045157060743644605758419070470506762624873219870724883056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082P07AtanH6_exact : hsum (-q11EdgeS004G031082P07AtanDown ^ 2) 6 0 = q11EdgeS004G031082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge8 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (-179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082P07AtanH5_exact : hsum (-q11EdgeS004G031082P07AtanDown ^ 2) 5 1 = q11EdgeS004G031082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge8 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (-179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-179833628046783393225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH6)) = q11EdgeS004G031082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P07AtanDown ^ 2) 5 0 q11EdgeS004G031082P07AtanH6 q11EdgeS004G031082P07AtanH5 q11EdgeS004G031082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4165d4e8b41a54ae : q11EdgeS004G031082P07AtanH4 = N3.frac (13296565513108499871228911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanH4_exact : hsum (-q11EdgeS004G031082P07AtanDown ^ 2) 4 2 = q11EdgeS004G031082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge8 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (-179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P07AtanH4 = N3.frac (13296565513108499871228911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4165d4e8b41a54ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-179833628046783393225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-179833628046783393225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH5) = N3.frac (-179833628046783393225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-179833628046783393225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296565513108499871228911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH5)) = N3.frac (13296565513108499871228911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296565513108499871228911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296565513108499871228911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH5)) = q11EdgeS004G031082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P07AtanDown ^ 2) 4 1 q11EdgeS004G031082P07AtanH5 q11EdgeS004G031082P07AtanH4 q11EdgeS004G031082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e7d13286d34aa54 : q11EdgeS004G031082P07AtanH3 = N3.frac (16074658212049100067929760215759525137987356784311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanH3_exact : hsum (-q11EdgeS004G031082P07AtanDown ^ 2) 3 3 = q11EdgeS004G031082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge8 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (-179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P07AtanH3 = N3.frac (16074658212049100067929760215759525137987356784311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e7d13286d34aa54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P07AtanH4 = N3.frac (13296565513108499871228911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4165d4e8b41a54ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-179833628046783393225 : Int) * (13296565513108499871228911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-265685512976004615824706302798296889700169775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH4) = N3.frac (-265685512976004615824706302798296889700169775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-265685512976004615824706302798296889700169775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074658212049100067929760215759525137987356784311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH4)) = N3.frac (16074658212049100067929760215759525137987356784311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074658212049100067929760215759525137987356784311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074658212049100067929760215759525137987356784311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH4)) = q11EdgeS004G031082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P07AtanDown ^ 2) 3 2 q11EdgeS004G031082P07AtanH4 q11EdgeS004G031082P07AtanH3 q11EdgeS004G031082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5047c4542d9437e6 : q11EdgeS004G031082P07AtanH2 = N3.frac (136032770167406169327736694438653448566891383530946545797824543534413257877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanH2_exact : hsum (-q11EdgeS004G031082P07AtanDown ^ 2) 2 4 = q11EdgeS004G031082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge8 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (-179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P07AtanH2 = N3.frac (136032770167406169327736694438653448566891383530946545797824543534413257877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5047c4542d9437e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P07AtanH3 = N3.frac (16074658212049100067929760215759525137987356784311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e7d13286d34aa54
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-179833628046783393225 : Int) * (16074658212049100067929760215759525137987356784311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2890764105884810035442623710255430364975305695222795507826793023692975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH3) = N3.frac (-2890764105884810035442623710255430364975305695222795507826793023692975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2890764105884810035442623710255430364975305695222795507826793023692975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136032770167406169327736694438653448566891383530946545797824543534413257877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH3)) = N3.frac (136032770167406169327736694438653448566891383530946545797824543534413257877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136032770167406169327736694438653448566891383530946545797824543534413257877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136032770167406169327736694438653448566891383530946545797824543534413257877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH3)) = q11EdgeS004G031082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P07AtanDown ^ 2) 2 3 q11EdgeS004G031082P07AtanH3 q11EdgeS004G031082P07AtanH2 q11EdgeS004G031082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6c30950219d1c1f2 : q11EdgeS004G031082P07AtanH1 = N3.frac (164456323805954601008401861161442964276748839817598593229972313700283067339518294107056732882306357) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanH1_exact : hsum (-q11EdgeS004G031082P07AtanDown ^ 2) 1 5 = q11EdgeS004G031082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge8 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (-179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P07AtanH1 = N3.frac (164456323805954601008401861161442964276748839817598593229972313700283067339518294107056732882306357) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c30950219d1c1f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P07AtanH2 = N3.frac (136032770167406169327736694438653448566891383530946545797824543534413257877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5047c4542d9437e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-179833628046783393225 : Int) * (136032770167406169327736694438653448566891383530946545797824543534413257877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-4892653318491778671603404537516182553136134621223351983296700675950515197009414903782603936665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH2) = N3.frac (-4892653318491778671603404537516182553136134621223351983296700675950515197009414903782603936665) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-4892653318491778671603404537516182553136134621223351983296700675950515197009414903782603936665 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164456323805954601008401861161442964276748839817598593229972313700283067339518294107056732882306357 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH2)) = N3.frac (164456323805954601008401861161442964276748839817598593229972313700283067339518294107056732882306357) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164456323805954601008401861161442964276748839817598593229972313700283067339518294107056732882306357 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164456323805954601008401861161442964276748839817598593229972313700283067339518294107056732882306357 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH2)) = q11EdgeS004G031082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P07AtanDown ^ 2) 1 4 q11EdgeS004G031082P07AtanH2 q11EdgeS004G031082P07AtanH1 q11EdgeS004G031082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58fe032bc98152a1 : q11EdgeS004G031082P07AtanH0 = N3.frac (198823382353570207600583247821608551447460512787411757693972106649705013353218659559771093245366831792375014267920074246177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanH0_exact : hsum (-q11EdgeS004G031082P07AtanDown ^ 2) 0 6 = q11EdgeS004G031082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge8 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (-179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P07AtanH0 = N3.frac (198823382353570207600583247821608551447460512787411757693972106649705013353218659559771093245366831792375014267920074246177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58fe032bc98152a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P07AtanH1 = N3.frac (164456323805954601008401861161442964276748839817598593229972313700283067339518294107056732882306357) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c30950219d1c1f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-179833628046783393225 : Int) * (164456323805954601008401861161442964276748839817598593229972313700283067339518294107056732882306357 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-9858259121753802922528422623362875926833260438452793988663803924853542078112426711598957203781228189529973981482743775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH1) = N3.frac (-9858259121753802922528422623362875926833260438452793988663803924853542078112426711598957203781228189529973981482743775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-9858259121753802922528422623362875926833260438452793988663803924853542078112426711598957203781228189529973981482743775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198823382353570207600583247821608551447460512787411757693972106649705013353218659559771093245366831792375014267920074246177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH1)) = N3.frac (198823382353570207600583247821608551447460512787411757693972106649705013353218659559771093245366831792375014267920074246177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198823382353570207600583247821608551447460512787411757693972106649705013353218659559771093245366831792375014267920074246177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198823382353570207600583247821608551447460512787411757693972106649705013353218659559771093245366831792375014267920074246177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P07AtanDown ^ 2)) * q11EdgeS004G031082P07AtanH1)) = q11EdgeS004G031082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P07AtanDown ^ 2) 0 5 q11EdgeS004G031082P07AtanH1 q11EdgeS004G031082P07AtanH0 q11EdgeS004G031082P07AtanH1_exact hBridge33
theorem q11EdgeS004G031082P07AtanP0_exact : (q11EdgeS004G031082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e76143435d218239 : q11EdgeS004G031082P07AtanP1 = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanP1_exact : (q11EdgeS004G031082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G031082P07AtanP1 = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e76143435d218239
  have hBridge2 : q11EdgeS004G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge10 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (179833628046783393225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P07AtanP0 * (q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179833628046783393225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (179833628046783393225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P07AtanP0 * (q11EdgeS004G031082P07AtanDown ^ 2)) = q11EdgeS004G031082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07AtanDown ^ 2) 0 q11EdgeS004G031082P07AtanP0 q11EdgeS004G031082P07AtanP1 q11EdgeS004G031082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b5fefbdf8cc4d32d : q11EdgeS004G031082P07AtanP2 = N3.frac (32340133776468838669793426481644975900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanP2_exact : (q11EdgeS004G031082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G031082P07AtanP2 = N3.frac (32340133776468838669793426481644975900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5fefbdf8cc4d32d
  have hBridge2 : q11EdgeS004G031082P07AtanP1 = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e76143435d218239
  have hBridge3 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge10 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179833628046783393225 : Int) * (179833628046783393225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (32340133776468838669793426481644975900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P07AtanP1 * (q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (32340133776468838669793426481644975900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32340133776468838669793426481644975900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (32340133776468838669793426481644975900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P07AtanP1 * (q11EdgeS004G031082P07AtanDown ^ 2)) = q11EdgeS004G031082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07AtanDown ^ 2) 1 q11EdgeS004G031082P07AtanP1 q11EdgeS004G031082P07AtanP2 q11EdgeS004G031082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_807e3cfa817885c6 : q11EdgeS004G031082P07AtanP3 = N3.frac (5815843588540713482349291826193523224792886369904587898265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanP3_exact : (q11EdgeS004G031082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G031082P07AtanP3 = N3.frac (5815843588540713482349291826193523224792886369904587898265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_807e3cfa817885c6
  have hBridge2 : q11EdgeS004G031082P07AtanP2 = N3.frac (32340133776468838669793426481644975900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5fefbdf8cc4d32d
  have hBridge3 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge10 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32340133776468838669793426481644975900625 : Int) * (179833628046783393225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5815843588540713482349291826193523224792886369904587898265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P07AtanP2 * (q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (5815843588540713482349291826193523224792886369904587898265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5815843588540713482349291826193523224792886369904587898265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5815843588540713482349291826193523224792886369904587898265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P07AtanP2 * (q11EdgeS004G031082P07AtanDown ^ 2)) = q11EdgeS004G031082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07AtanDown ^ 2) 2 q11EdgeS004G031082P07AtanP2 q11EdgeS004G031082P07AtanP3 q11EdgeS004G031082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ee1598da14a4eb96 : q11EdgeS004G031082P07AtanP4 = N3.frac (1045884252679900628777182415101932727921854256465347727815991392813637029875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanP4_exact : (q11EdgeS004G031082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G031082P07AtanP4 = N3.frac (1045884252679900628777182415101932727921854256465347727815991392813637029875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee1598da14a4eb96
  have hBridge2 : q11EdgeS004G031082P07AtanP3 = N3.frac (5815843588540713482349291826193523224792886369904587898265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_807e3cfa817885c6
  have hBridge3 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge10 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5815843588540713482349291826193523224792886369904587898265625 : Int) * (179833628046783393225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1045884252679900628777182415101932727921854256465347727815991392813637029875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P07AtanP3 * (q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (1045884252679900628777182415101932727921854256465347727815991392813637029875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1045884252679900628777182415101932727921854256465347727815991392813637029875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1045884252679900628777182415101932727921854256465347727815991392813637029875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P07AtanP3 * (q11EdgeS004G031082P07AtanDown ^ 2)) = q11EdgeS004G031082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07AtanDown ^ 2) 3 q11EdgeS004G031082P07AtanP3 q11EdgeS004G031082P07AtanP4 q11EdgeS004G031082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac6cccfe9e2f9cdd : q11EdgeS004G031082P07AtanP5 = N3.frac (188085159676425267013440968495590228107392848695270982926064609923225270730851704322018972359853515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanP5_exact : (q11EdgeS004G031082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G031082P07AtanP5 = N3.frac (188085159676425267013440968495590228107392848695270982926064609923225270730851704322018972359853515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac6cccfe9e2f9cdd
  have hBridge2 : q11EdgeS004G031082P07AtanP4 = N3.frac (1045884252679900628777182415101932727921854256465347727815991392813637029875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee1598da14a4eb96
  have hBridge3 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge10 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1045884252679900628777182415101932727921854256465347727815991392813637029875390625 : Int) * (179833628046783393225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (188085159676425267013440968495590228107392848695270982926064609923225270730851704322018972359853515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P07AtanP4 * (q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (188085159676425267013440968495590228107392848695270982926064609923225270730851704322018972359853515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188085159676425267013440968495590228107392848695270982926064609923225270730851704322018972359853515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (188085159676425267013440968495590228107392848695270982926064609923225270730851704322018972359853515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P07AtanP4 * (q11EdgeS004G031082P07AtanDown ^ 2)) = q11EdgeS004G031082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07AtanDown ^ 2) 4 q11EdgeS004G031082P07AtanP4 q11EdgeS004G031082P07AtanP5 q11EdgeS004G031082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a9b657c7989b8c88 : q11EdgeS004G031082P07AtanP6 = N3.frac (33824036646370123822824931157411122911354063922141254472784045157060743644605758419070470506762624873219870724883056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanP6_exact : (q11EdgeS004G031082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G031082P07AtanP6 = N3.frac (33824036646370123822824931157411122911354063922141254472784045157060743644605758419070470506762624873219870724883056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9b657c7989b8c88
  have hBridge2 : q11EdgeS004G031082P07AtanP5 = N3.frac (188085159676425267013440968495590228107392848695270982926064609923225270730851704322018972359853515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac6cccfe9e2f9cdd
  have hBridge3 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13410206115 : Int) * (13410206115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (179833628046783393225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P07AtanDown ^ 2) = (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanDown) := pow_two q11EdgeS004G031082P07AtanDown
  have hBridge10 : (q11EdgeS004G031082P07AtanDown ^ 2) = N3.frac (179833628046783393225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188085159676425267013440968495590228107392848695270982926064609923225270730851704322018972359853515625 : Int) * (179833628046783393225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33824036646370123822824931157411122911354063922141254472784045157060743644605758419070470506762624873219870724883056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P07AtanP5 * (q11EdgeS004G031082P07AtanDown ^ 2)) = N3.frac (33824036646370123822824931157411122911354063922141254472784045157060743644605758419070470506762624873219870724883056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33824036646370123822824931157411122911354063922141254472784045157060743644605758419070470506762624873219870724883056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33824036646370123822824931157411122911354063922141254472784045157060743644605758419070470506762624873219870724883056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P07AtanP5 * (q11EdgeS004G031082P07AtanDown ^ 2)) = q11EdgeS004G031082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P07AtanDown ^ 2) 5 q11EdgeS004G031082P07AtanP5 q11EdgeS004G031082P07AtanP6 q11EdgeS004G031082P07AtanP5_exact hBridge19
def q11EdgeS004G031082P07AtanSeries : QI := ⟨((41903077110302522983148826615823531061508064119440358025290281650649679849555748450724041457591322532475263528612233038773880801154182904835619817540214853865 : Rat) / (1001 * 2 ^ 520)), ((41903077113427393282015204691881182535586988083221235527672795140617820541269077765036956549758205739929179599002875476982751789520887016272905979244604288791 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G031082P07AtanShifted : QI := ⟨((1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G031082P07AtanPositive : QI := ⟨((1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G031082P07AtanValue : QI := ⟨((360473246417 : Rat) / 549755813888), ((180236623209 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_099589d462c0b284 : q11EdgeS004G031082P07AtanSeries.lo = N3.frac (41903077110302522983148826615823531061508064119440358025290281650649679849555748450724041457591322532475263528612233038773880801154182904835619817540214853865) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_194626c0a44229a1 : q11EdgeS004G031082P07AtanSeries.hi = N3.frac (41903077113427393282015204691881182535586988083221235527672795140617820541269077765036956549758205739929179599002875476982751789520887016272905979244604288791) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanSeries_exact : atser q11EdgeS004G031082P07AtanRatio = q11EdgeS004G031082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082P07AtanRatio q11EdgeS004G031082P07AtanDown q11EdgeS004G031082P07AtanUp q11EdgeS004G031082P07AtanH0 q11EdgeS004G031082P07AtanP6 q11EdgeS004G031082P07AtanSeries
    q11EdgeS004G031082P07AtanDown_exact q11EdgeS004G031082P07AtanUp_exact q11EdgeS004G031082P07AtanH0_exact q11EdgeS004G031082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P07AtanDown = N3.frac (13410206115) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082P07AtanUp = N3.frac (3352551529) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G031082P07AtanH0 = N3.frac (198823382353570207600583247821608551447460512787411757693972106649705013353218659559771093245366831792375014267920074246177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58fe032bc98152a1
  have hBridge7 : q11EdgeS004G031082P07AtanP6 = N3.frac (33824036646370123822824931157411122911354063922141254472784045157060743644605758419070470506762624873219870724883056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9b657c7989b8c88
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13410206115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13410206115 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G031082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (13410206115 : Int) * (198823382353570207600583247821608551447460512787411757693972106649705013353218659559771093245366831792375014267920074246177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (2666262537842830290047160947503895425757027069802784848050603043233306333015489523360545522639253483120283826708874027987336820772355 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanH0) = N3.frac (2666262537842830290047160947503895425757027069802784848050603043233306333015489523360545522639253483120283826708874027987336820772355) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13410206115 : Int) * (33824036646370123822824931157411122911354063922141254472784045157060743644605758419070470506762624873219870724883056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (453587303069136727042154068381568668034856870938799534624699703439652119849339528315631556205715300928304210134336248822000732421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanP6) = N3.frac (453587303069136727042154068381568668034856870938799534624699703439652119849339528315631556205715300928304210134336248822000732421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (453587303069136727042154068381568668034856870938799534624699703439652119849339528315631556205715300928304210134336248822000732421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (453587303069136727042154068381568668034856870938799534624699703439652119849339528315631556205715300928304210134336248822000732421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanP6) / (13 : Rat)) = N3.frac (453587303069136727042154068381568668034856870938799534624699703439652119849339528315631556205715300928304210134336248822000732421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2666262537842830290047160947503895425757027069802784848050603043233306333015489523360545522639253483120283826708874027987336820772355 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (453587303069136727042154068381568668034856870938799534624699703439652119849339528315631556205715300928304210134336248822000732421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (41903077110302522983148826615823531061508064119440358025290281650649679849555748450724041457591322532475263528612233038773880801154182904835619817540214853865 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanH0) - ((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanP6) / (13 : Rat))) = N3.frac (41903077110302522983148826615823531061508064119440358025290281650649679849555748450724041457591322532475263528612233038773880801154182904835619817540214853865) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2666262537842830290047160947503895425757027069802784848050603043233306333015489523360545522639253483120283826708874027987336820772355 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (453587303069136727042154068381568668034856870938799534624699703439652119849339528315631556205715300928304210134336248822000732421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (41903077110302522983148896468268203708564028611166888786865159018607804424684080654478371164017779330762624135871888718930223760002543592617938405653007822615 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanH0) + ((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanP6) / (13 : Rat))) = N3.frac (41903077110302522983148896468268203708564028611166888786865159018607804424684080654478371164017779330762624135871888718930223760002543592617938405653007822615) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3352551529 : Int) * 1099511627776 - (13410206115 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G031082P07AtanUp - q11EdgeS004G031082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((41903077110302522983148896468268203708564028611166888786865159018607804424684080654478371164017779330762624135871888718930223760002543592617938405653007822615 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (41903077113427393282015204691881182535586988083221235527672795140617820541269077765036956549758205739929179599002875476982751789520887016272905979244604288791 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanH0) + ((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P07AtanUp - q11EdgeS004G031082P07AtanDown)) = N3.frac (41903077113427393282015204691881182535586988083221235527672795140617820541269077765036956549758205739929179599002875476982751789520887016272905979244604288791) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G031082P07AtanSeries.lo = N3.frac (41903077110302522983148826615823531061508064119440358025290281650649679849555748450724041457591322532475263528612233038773880801154182904835619817540214853865) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_099589d462c0b284
  have hBridge52 : q11EdgeS004G031082P07AtanSeries.hi = N3.frac (41903077113427393282015204691881182535586988083221235527672795140617820541269077765036956549758205739929179599002875476982751789520887016272905979244604288791) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_194626c0a44229a1
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (41903077110302522983148826615823531061508064119440358025290281650649679849555748450724041457591322532475263528612233038773880801154182904835619817540214853865 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (41903077110302522983148826615823531061508064119440358025290281650649679849555748450724041457591322532475263528612233038773880801154182904835619817540214853865 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanH0) - ((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanP6) / (13 : Rat))) = q11EdgeS004G031082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (41903077113427393282015204691881182535586988083221235527672795140617820541269077765036956549758205739929179599002875476982751789520887016272905979244604288791 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (41903077113427393282015204691881182535586988083221235527672795140617820541269077765036956549758205739929179599002875476982751789520887016272905979244604288791 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanH0) + ((q11EdgeS004G031082P07AtanDown * q11EdgeS004G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P07AtanUp - q11EdgeS004G031082P07AtanDown)) = q11EdgeS004G031082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d8110e312ec2c9d2 : q11EdgeS004G031082P07AtanShifted.lo = N3.frac (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4219da55d78a4cf : q11EdgeS004G031082P07AtanShifted.hi = N3.frac (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanShifted_exact : atanS q11EdgeS004G031082P07AtanReduced = q11EdgeS004G031082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082P07AtanReduced q11EdgeS004G031082P07AtanRatio q11EdgeS004G031082P07AtanIndex q11EdgeS004G031082P07AtanSeries q11EdgeS004G031082P07AtanShifted
    q11EdgeS004G031082P07AtanIndex_exact q11EdgeS004G031082P07AtanRatio_exact q11EdgeS004G031082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082P07AtanSeries.lo = N3.frac (41903077110302522983148826615823531061508064119440358025290281650649679849555748450724041457591322532475263528612233038773880801154182904835619817540214853865) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_099589d462c0b284
  have hBridge9 : q11EdgeS004G031082P07AtanSeries.hi = N3.frac (41903077113427393282015204691881182535586988083221235527672795140617820541269077765036956549758205739929179599002875476982751789520887016272905979244604288791) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_194626c0a44229a1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (41903077110302522983148826615823531061508064119440358025290281650649679849555748450724041457591322532475263528612233038773880801154182904835619817540214853865 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G031082P07AtanSeries.lo) = N3.frac (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (41903077113427393282015204691881182535586988083221235527672795140617820541269077765036956549758205739929179599002875476982751789520887016272905979244604288791 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G031082P07AtanSeries.hi) = N3.frac (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082P07AtanShifted.lo = N3.frac (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8110e312ec2c9d2
  have hBridge21 : q11EdgeS004G031082P07AtanShifted.hi = N3.frac (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4219da55d78a4cf
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G031082P07AtanSeries.lo) = q11EdgeS004G031082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G031082P07AtanSeries.hi) = q11EdgeS004G031082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1277d1dfa9ae4084 : q11EdgeS004G031082P07AtanPositive.lo = N3.frac (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4530fcfea7f83e50 : q11EdgeS004G031082P07AtanPositive.hi = N3.frac (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P07AtanPositive_exact : atanP q11EdgeS004G031082P07AtanMagnitude = q11EdgeS004G031082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082P07AtanMagnitude q11EdgeS004G031082P07AtanReduced q11EdgeS004G031082P07AtanShifted q11EdgeS004G031082P07AtanPositive
    q11EdgeS004G031082P07AtanReduced_exact q11EdgeS004G031082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P07AtanMagnitude = N3.frac (579820701669694118147) (753764745331250000000) := rfl
  have hInt5 : 0 < (753764745331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753764745331249999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (579820701669694118147 : Int) * 1 ≤ (1 : Int) * 753764745331250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173944043661555881853 rfl
  have hBridge8 : q11EdgeS004G031082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P07AtanShifted.lo = N3.frac (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8110e312ec2c9d2
  have hBridge10 : q11EdgeS004G031082P07AtanShifted.hi = N3.frac (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4219da55d78a4cf
  have hBridge11 : q11EdgeS004G031082P07AtanPositive.lo = N3.frac (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1277d1dfa9ae4084
  have hBridge12 : q11EdgeS004G031082P07AtanPositive.hi = N3.frac (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4530fcfea7f83e50
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G031082P07AtanShifted.lo = q11EdgeS004G031082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G031082P07AtanShifted.hi = q11EdgeS004G031082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G031082P07AtanValue_exact : atanI q11EdgeS004G031082P07AtanArgument = q11EdgeS004G031082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082P07AtanArgument q11EdgeS004G031082P07AtanMagnitude q11EdgeS004G031082P07AtanPositive q11EdgeS004G031082P07AtanValue
    q11EdgeS004G031082P07AtanMagnitude_exact q11EdgeS004G031082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P07AtanArgument = N3.frac (579820701669694118147) (753764745331250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (753764745331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753764745331249999999 rfl
  have hInt7 : (0 : Int) * 753764745331250000000 ≤ (579820701669694118147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579820701669694118147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P07AtanPositive.lo = N3.frac (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1277d1dfa9ae4084
  have hBridge10 : q11EdgeS004G031082P07AtanPositive.hi = N3.frac (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4530fcfea7f83e50
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (720946492834 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1188974053245232572043456017040805246485087801724822021874317169558819650161957204722292014747589332887253810448825524682051320597843010327911686835660654150197710005706162176 rfl
  have hInt13 : (1074249402299435667082756300177942493112727056703153181123238799206989764567041823359215318011725725152825210842622996963166125271375546189764273324232463386525267602474011901 : Int) * 1099511627776 < ((720946492834 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 449357946006786433898145426221408129199341542319731905262070160173295314938582409996784666461525697766764974957018290858061916303372628895279241222822033849802289994293837823 rfl
  have hBridge14 : (rdn q11EdgeS004G031082P07AtanPositive.lo) = N3.frac (720946492834) 1099511627776 := root129_rdn_cert (720946492834 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((720946492836 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1188974055046634278177064381497822376400874297940818053534433806697245215877686985146069939883816941662202066889462594508402415281191847981011604431139663628616121613302104063 rfl
  have hInt17 : (1074249402300925721357459425800192583538422173372675044492048435255158836264808727367906762149040240296000935430321790585647951954523997175141044162349227271620002414809838339 : Int) * 1099511627776 ≤ (720946492836 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 449357944205384727764537061764390999283555046103735873601953523034869749222852629573006741325298088991816718516381221031710821620023791242179323627343024371383878386697895936 rfl
  have hBridge18 : (rup q11EdgeS004G031082P07AtanPositive.hi) = N3.frac (720946492836) 1099511627776 := root129_rup_cert (720946492836 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082P07AtanValue.lo = N3.frac (360473246417) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G031082P07AtanValue.hi = N3.frac (180236623209) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (720946492834 : Int) * 549755813888 = (360473246417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082P07AtanPositive.lo) = q11EdgeS004G031082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (720946492836 : Int) * 274877906944 = (180236623209 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082P07AtanPositive.hi) = q11EdgeS004G031082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082P07 : EV := ⟨⟨((10918494367 : Rat) / 549755813888), ((5459247225 : Rat) / 274877906944)⟩, ⟨((384701980483 : Rat) / 2199023255552), ((384701980933 : Rat) / 2199023255552)⟩, ⟨((360473246417 : Rat) / 549755813888), ((180236623209 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G031082P07AtU_exact : edge q11EdgeS004G031082P07U q11EdgeS004G031082Y = q11EdgeS004G031082P07 := by
  refine q11Edge082_exact q11EdgeS004G031082P07U q11EdgeS004G031082Y q11EdgeS004G031082P07LogArgument q11EdgeS004G031082P07AtanArgument q11EdgeS004G031082P07LogValue q11EdgeS004G031082P07AtanValue q11EdgeS004G031082P07
    q11EdgeS004G031082P07LogArgument_exact q11EdgeS004G031082P07AtanArgument_exact q11EdgeS004G031082P07LogValue_exact q11EdgeS004G031082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P07U = N3.frac (579820701669694118147) (798348728301682780625) := rfl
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
  have hInt17 : 0 < (798348728301682780625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798348728301682780624 rfl
  have hInt18 : (0 : Int) * 798348728301682780625 ≤ (579820701669694118147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579820701669694118147 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082P07LogValue.lo = N3.frac (384701980483) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082P07LogValue.hi = N3.frac (384701980933) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (384701980483 : Int) * (2199023255552 : Int) = (384701980483 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.lo) = N3.frac (384701980483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (384701980933 : Int) * (2199023255552 : Int) = (384701980933 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.hi) = N3.frac (384701980933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082P07AtanValue.lo = N3.frac (360473246417) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G031082P07AtanValue.hi = N3.frac (180236623209) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((384701980483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1814321275069 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1814321275069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (798348728301682780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1755587419575765588249967329280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (579820701669694118147 : Int) * (-1814321275069 : Int) * (1755587419575765588249967329280000 : Int) = (-1051981034764761689711674571577143 : Int) * 798348728301682780625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1051981034764761689711674571577143) (1755587419575765588249967329280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (360473246417 : Int) * (5486210686174267463281147904 : Int) = (3396400309802986644257890625 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082P07AtanValue.lo) = N3.frac (3396400309802986644257890625) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1755587419575765588249967329280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (135045186121212737557689794560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1051981034764761689711674571577143 : Int) * 5486210686174267463281147904 + (3396400309802986644257890625 : Int) * 1755587419575765588249967329280000) * (135045186121212737557689794560000 : Int) = (2682081874784156650065417570989 : Int) * 1755587419575765588249967329280000 * 5486210686174267463281147904 := rfl
  have hBridge57 : ((q11EdgeS004G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P07AtanValue.lo)) = N3.frac (2682081874784156650065417570989) (135045186121212737557689794560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((384701980933 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1814321274619 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1814321274619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (798348728301682780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1755587419575765588249967329280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (579820701669694118147 : Int) * (-1814321274619 : Int) * (1755587419575765588249967329280000 : Int) = (-1051981034503842373960312218410993 : Int) * 798348728301682780625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1051981034503842373960312218410993) (1755587419575765588249967329280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (180236623209 : Int) * (2743105343087133731640573952 : Int) = (1698200154906204351787265625 : Int) * 1277357965282692449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082P07AtanValue.hi) = N3.frac (1698200154906204351787265625) (2743105343087133731640573952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1755587419575765588249967329280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1755587419575765588249967329280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1051981034503842373960312218410993 : Int) * 2743105343087133731640573952 + (1698200154906204351787265625 : Int) * 1755587419575765588249967329280000) * (1755587419575765588249967329280000 : Int) = (34867064636128411183537781589007 : Int) * 1755587419575765588249967329280000 * 2743105343087133731640573952 := rfl
  have hBridge77 : ((q11EdgeS004G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P07AtanValue.hi)) = N3.frac (34867064636128411183537781589007) (1755587419575765588249967329280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (135045186121212737557689794560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (21836988734 : Int) * 135045186121212737557689794560000 ≤ (2682081874784156650065417570989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62578178504231771489772937150464 rfl
  have hInt80 : (2682081874784156650065417570989 : Int) * 1099511627776 < ((21836988734 : Int)+1) * 135045186121212737557689794560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72467007616980966067916857409535 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P07AtanValue.lo))) = N3.frac (21836988734) 1099511627776 := root129_rdn_cert (21836988734 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1755587419575765588249967329280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((21836988900 : Int)-1) * 1755587419575765588249967329280000 < (34867064636128411183537781589007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1340506078931527522725012734738431 rfl
  have hInt84 : (34867064636128411183537781589007 : Int) * 1099511627776 ≤ (21836988900 : Int) * 1755587419575765588249967329280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415081340644238065524954594541568 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P07AtanValue.hi))) = N3.frac (21836988900) 1099511627776 := root129_rup_cert (21836988900 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082P07.g.lo = N3.frac (10918494367) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21836988734 : Int) * 549755813888 = (10918494367 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P07AtanValue.lo))) = q11EdgeS004G031082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082P07.g.hi = N3.frac (5459247225) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21836988900 : Int) * 274877906944 = (5459247225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P07AtanValue.hi))) = q11EdgeS004G031082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082P07.l.lo = N3.frac (384701980483) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (384701980483 : Int) * 2199023255552 = (384701980483 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.lo) = q11EdgeS004G031082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082P07.l.hi = N3.frac (384701980933) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (384701980933 : Int) * 2199023255552 = (384701980933 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P07LogValue.hi) = q11EdgeS004G031082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082P07.a.lo = N3.frac (360473246417) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (360473246417 : Int) * 549755813888 = (360473246417 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G031082P07AtanValue.lo = q11EdgeS004G031082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082P07.a.hi = N3.frac (180236623209) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (180236623209 : Int) * 274877906944 = (180236623209 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G031082P07AtanValue.hi = q11EdgeS004G031082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082P07_exact : edge (q11EdgeS004G031082X - pinnedEdge 7) q11EdgeS004G031082Y = q11EdgeS004G031082P07 := by
  rw [q11EdgeS004G031082P07U_exact]
  exact q11EdgeS004G031082P07AtU_exact

end Li2Lean.P0.Q11Data
end
