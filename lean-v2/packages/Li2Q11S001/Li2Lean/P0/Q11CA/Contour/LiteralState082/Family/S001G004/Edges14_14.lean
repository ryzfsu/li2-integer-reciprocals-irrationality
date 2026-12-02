/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082E0U : Rat := ((751945278600549850361 : Rat) / 312864323564914445000)
def q11EdgeS001G004082E0LogArgument : Rat := ((566018748636773483045937463484619491830321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082E0AtanArgument : Rat := ((751945278600549850361 : Rat) / 24434537587500000000)
theorem q11EdgeS001G004082E0U_exact : q11EdgeS001G004082X = q11EdgeS001G004082E0U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082E0U = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751945278600549850361 : Int) * 312864323564914445000 = (751945278600549850361 : Int) * 312864323564914445000 := rfl
  have hBridge6 : q11EdgeS001G004082X = q11EdgeS001G004082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G004082E0LogArgument_exact : q11EdgeS001G004082E0U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082E0LogArgument := by
  have hBridge1 : q11EdgeS001G004082E0U = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751945278600549850361 : Int) * (751945278600549850361 : Int) * (97884084959731480094819800169658025000000 : Int) = (565421702009658532725781213484619491830321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082E0U * q11EdgeS001G004082E0U) = N3.frac (565421702009658532725781213484619491830321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0U ^ 2) = (q11EdgeS001G004082E0U * q11EdgeS001G004082E0U) := pow_two q11EdgeS001G004082E0U
  have hBridge8 : (q11EdgeS001G004082E0U ^ 2) = N3.frac (565421702009658532725781213484619491830321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((565421702009658532725781213484619491830321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (566018748636773483045937463484619491830321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082E0U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (566018748636773483045937463484619491830321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082E0LogArgument = N3.frac (566018748636773483045937463484619491830321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (566018748636773483045937463484619491830321 : Int) * 97884084959731480094819800169658025000000 = (566018748636773483045937463484619491830321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082E0U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082E0AtanArgument_exact : q11EdgeS001G004082E0U / q11EdgeS001G004082Y = q11EdgeS001G004082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G004082E0U = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751945278600549850361 : Int) * 62572864712982889 * (24434537587500000000 : Int) = (751945278600549850361 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082E0U / q11EdgeS001G004082Y) = N3.frac (751945278600549850361) (24434537587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082E0AtanArgument = N3.frac (751945278600549850361) (24434537587500000000) := rfl
  have hInt10 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751945278600549850361 : Int) * 24434537587500000000 = (751945278600549850361 : Int) * 24434537587500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082E0U / q11EdgeS001G004082Y) = q11EdgeS001G004082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082E0LogK : Int := 3
def q11EdgeS001G004082E0LogDown : Rat := ((198686600815 : Rat) / 274877906944)
def q11EdgeS001G004082E0LogUp : Rat := ((794746403261 : Rat) / 1099511627776)
def q11EdgeS001G004082E0LogY : Rat := ((-76191306129 : Rat) / 473564507759)
theorem q11EdgeS001G004082E0LogK_exact : logRed q11EdgeS001G004082E0LogArgument = q11EdgeS001G004082E0LogK := by
  have hBridge1 : q11EdgeS001G004082E0LogArgument = N3.frac (566018748636773483045937463484619491830321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-44753020253621784473643337512071207735919 : Int) * 566018748636773483045937463484619491830321 + (258786180941387131273131691987433851233349 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082E0LogArgument.num = (566018748636773483045937463484619491830321 : Int) ∧ q11EdgeS001G004082E0LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (-44753020253621784473643337512071207735919) (258786180941387131273131691987433851233349) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 566018748636773483045937463484619491830321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (566018748636773483045937463484619491830321 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 566018748636773483045937463484619491830321 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391536339838925920379279200678632100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (566018748636773483045937463484619491830321 : Int) * 1 * (391536339838925920379279200678632100000000 : Int) = (566018748636773483045937463484619491830321 : Int) * 97884084959731480094819800169658025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082E0LogArgument / pow2z (2 : Int)) = N3.frac (566018748636773483045937463484619491830321) (391536339838925920379279200678632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391536339838925920379279200678632100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391536339838925920379279200678632099999999 rfl
  have hInt41 : (4 : Int) * 391536339838925920379279200678632100000000 < (566018748636773483045937463484619491830321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131910886554616767620695587739330075490962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G004082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G004082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 566018748636773483045937463484619491830321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G004082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G004082E0LogDown_exact : rdn (q11EdgeS001G004082E0LogArgument / pow2z q11EdgeS001G004082E0LogK) = q11EdgeS001G004082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G004082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E0LogArgument = N3.frac (566018748636773483045937463484619491830321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783072679677851840758558401357264200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566018748636773483045937463484619491830321 : Int) * 1 * (783072679677851840758558401357264200000000 : Int) = (566018748636773483045937463484619491830321 : Int) * 97884084959731480094819800169658025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E0LogArgument / pow2z q11EdgeS001G004082E0LogK) = N3.frac (566018748636773483045937463484619491830321) (783072679677851840758558401357264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783072679677851840758558401357264200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794746403260 : Int) * 783072679677851840758558401357264200000000 ≤ (566018748636773483045937463484619491830321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210547390397279518533313378772884302596096 rfl
  have hInt18 : (566018748636773483045937463484619491830321 : Int) * 1099511627776 < ((794746403260 : Int)+1) * 783072679677851840758558401357264200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572525289280572322225245022584379897403903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082E0LogArgument / pow2z q11EdgeS001G004082E0LogK)) = N3.frac (794746403260) 1099511627776 := root129_rdn_cert (794746403260 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082E0LogDown = N3.frac (198686600815) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794746403260 : Int) * 274877906944 = (198686600815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082E0LogArgument / pow2z q11EdgeS001G004082E0LogK)) = q11EdgeS001G004082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082E0LogUp_exact : rup (q11EdgeS001G004082E0LogArgument / pow2z q11EdgeS001G004082E0LogK) = q11EdgeS001G004082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G004082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E0LogArgument = N3.frac (566018748636773483045937463484619491830321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783072679677851840758558401357264200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566018748636773483045937463484619491830321 : Int) * 1 * (783072679677851840758558401357264200000000 : Int) = (566018748636773483045937463484619491830321 : Int) * 97884084959731480094819800169658025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E0LogArgument / pow2z q11EdgeS001G004082E0LogK) = N3.frac (566018748636773483045937463484619491830321) (783072679677851840758558401357264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783072679677851840758558401357264200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794746403261 : Int)-1) * 783072679677851840758558401357264200000000 < (566018748636773483045937463484619491830321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210547390397279518533313378772884302596095 rfl
  have hInt18 : (566018748636773483045937463484619491830321 : Int) * 1099511627776 ≤ (794746403261 : Int) * 783072679677851840758558401357264200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572525289280572322225245022584379897403904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082E0LogArgument / pow2z q11EdgeS001G004082E0LogK)) = N3.frac (794746403261) 1099511627776 := root129_rup_cert (794746403261 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082E0LogUp = N3.frac (794746403261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794746403261 : Int) * 1099511627776 = (794746403261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082E0LogArgument / pow2z q11EdgeS001G004082E0LogK)) = q11EdgeS001G004082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082E0LogY_exact : logCoordinate q11EdgeS001G004082E0LogDown = q11EdgeS001G004082E0LogY := by
  have hBridge1 : q11EdgeS001G004082E0LogDown = N3.frac (198686600815) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((198686600815 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-76191306129 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082E0LogDown - (1 : Rat)) = N3.frac (-76191306129) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((198686600815 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (473564507759 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082E0LogDown + (1 : Rat)) = N3.frac (473564507759) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-76191306129 : Int) * 274877906944 * (473564507759 : Int) = (-76191306129 : Int) * 274877906944 * (473564507759 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082E0LogDown - (1 : Rat)) / (q11EdgeS001G004082E0LogDown + (1 : Rat))) = N3.frac (-76191306129) (473564507759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082E0LogDown = ((q11EdgeS001G004082E0LogDown - (1 : Rat)) / (q11EdgeS001G004082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082E0LogDown = N3.frac (-76191306129) (473564507759) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt23 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-76191306129 : Int) * 473564507759 = (-76191306129 : Int) * 473564507759 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082E0LogDown = q11EdgeS001G004082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082E0LogH0 : Rat := ((31473434386682326758072464212027707144026276705595936309747823404331218804353961402003723734987352197313957602469410836 : Rat) / 31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055)
def q11EdgeS001G004082E0LogH1 : Rat := ((141323511910799572918062137933278054050532281623353634078504376384064521537570654721582539785623 : Rat) / 417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965)
def q11EdgeS001G004082E0LogH2 : Rat := ((126411378256188724100598312714450803672104661224846896061498313742048416 : Rat) / 620351111468892484457048499218428775933367621126369150871193829782359255)
def q11EdgeS001G004082E0LogH3 : Rat := ((80658381793513378880855912817006781362744955793 : Rat) / 553234517193414549877012852188041859289526036171)
def q11EdgeS001G004082E0LogH4 : Rat := ((2519142809266050619904660 : Rat) / 22202070957893373149006019)
def q11EdgeS001G004082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082E0LogP1 : Rat := ((5805115129642992964641 : Rat) / 224263343009023971202081)
def q11EdgeS001G004082E0LogP2 : Rat := ((33699361668409983015169502259955822276258881 : Rat) / 50294047017583140897910259289821987208138730561)
def q11EdgeS001G004082E0LogP3 : Rat := ((195628674280597926241673725044233529100802991236811255804595226721 : Rat) / 11279111117616226990128154531244159562424865838661257288567160541497441)
def q11EdgeS001G004082E0LogP4 : Rat := ((1135646976858300074036036460036316693500158816215326705057782831020417066629333331372161 : Rat) / 2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721)
def q11EdgeS001G004082E0LogP5 : Rat := ((6592561447293443665444122830124446800580946097193949229451281913060555613107911866004770018316151653884759201 : Rat) / 567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401)
def q11EdgeS001G004082E0LogP6 : Rat := ((38270578200784276554352064953215761379279565449229728971276884948163611389755278554373820870068048489349281482992568572217392411841 : Rat) / 127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481)
theorem q11EdgeS001G004082E0LogH6_exact : hsum (q11EdgeS001G004082E0LogY ^ 2) 6 0 = q11EdgeS001G004082E0LogH6 := by
  have hBridge1 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt2 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge6 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge8 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082E0LogH5_exact : hsum (q11EdgeS001G004082E0LogY ^ 2) 5 1 = q11EdgeS001G004082E0LogH5 := by
  have hBridge1 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt2 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge6 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge8 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5805115129642992964641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224263343009023971202081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH6)) = q11EdgeS001G004082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 5 0 q11EdgeS001G004082E0LogH6 q11EdgeS001G004082E0LogH5 q11EdgeS001G004082E0LogH6_exact hBridge32
theorem q11EdgeS001G004082E0LogH4_exact : hsum (q11EdgeS001G004082E0LogY ^ 2) 4 2 = q11EdgeS001G004082E0LogH4 := by
  have hBridge1 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt2 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge6 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge8 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E0LogH4 = N3.frac (2519142809266050619904660) (22202070957893373149006019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2466896773099263683222891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5805115129642992964641 : Int) * (1 : Int) * (2466896773099263683222891 : Int) = (5805115129642992964641 : Int) * 224263343009023971202081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH5) = N3.frac (5805115129642992964641) (2466896773099263683222891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2466896773099263683222891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22202070957893373149006019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2466896773099263683222891 + (5805115129642992964641 : Int) * 9) * (22202070957893373149006019 : Int) = (2519142809266050619904660 : Int) * 9 * 2466896773099263683222891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH5)) = N3.frac (2519142809266050619904660) (22202070957893373149006019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22202070957893373149006019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22202070957893373149006019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2519142809266050619904660 : Int) * 22202070957893373149006019 = (2519142809266050619904660 : Int) * 22202070957893373149006019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH5)) = q11EdgeS001G004082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 4 1 q11EdgeS001G004082E0LogH5 q11EdgeS001G004082E0LogH4 q11EdgeS001G004082E0LogH5_exact hBridge32
theorem q11EdgeS001G004082E0LogH3_exact : hsum (q11EdgeS001G004082E0LogY ^ 2) 3 3 = q11EdgeS001G004082E0LogH3 := by
  have hBridge1 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt2 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge6 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge8 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E0LogH3 = N3.frac (80658381793513378880855912817006781362744955793) (553234517193414549877012852188041859289526036171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E0LogH4 = N3.frac (2519142809266050619904660) (22202070957893373149006019) := rfl
  have hInt19 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22202070957893373149006019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (553234517193414549877012852188041859289526036171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5805115129642992964641 : Int) * (2519142809266050619904660 : Int) * (553234517193414549877012852188041859289526036171 : Int) = (1624879337311300326996933933000801464241236340 : Int) * 224263343009023971202081 * 22202070957893373149006019 := rfl
  have hBridge23 : ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH4) = N3.frac (1624879337311300326996933933000801464241236340) (553234517193414549877012852188041859289526036171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (553234517193414549877012852188041859289526036171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (553234517193414549877012852188041859289526036171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 553234517193414549877012852188041859289526036171 + (1624879337311300326996933933000801464241236340 : Int) * 7) * (553234517193414549877012852188041859289526036171 : Int) = (80658381793513378880855912817006781362744955793 : Int) * 7 * 553234517193414549877012852188041859289526036171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH4)) = N3.frac (80658381793513378880855912817006781362744955793) (553234517193414549877012852188041859289526036171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (553234517193414549877012852188041859289526036171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (553234517193414549877012852188041859289526036171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80658381793513378880855912817006781362744955793 : Int) * 553234517193414549877012852188041859289526036171 = (80658381793513378880855912817006781362744955793 : Int) * 553234517193414549877012852188041859289526036171 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH4)) = q11EdgeS001G004082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 3 2 q11EdgeS001G004082E0LogH4 q11EdgeS001G004082E0LogH3 q11EdgeS001G004082E0LogH4_exact hBridge32
theorem q11EdgeS001G004082E0LogH2_exact : hsum (q11EdgeS001G004082E0LogY ^ 2) 2 4 = q11EdgeS001G004082E0LogH2 := by
  have hBridge1 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt2 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge6 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge8 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E0LogH2 = N3.frac (126411378256188724100598312714450803672104661224846896061498313742048416) (620351111468892484457048499218428775933367621126369150871193829782359255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E0LogH3 = N3.frac (80658381793513378880855912817006781362744955793) (553234517193414549877012852188041859289526036171) := rfl
  have hInt19 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553234517193414549877012852188041859289526036171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124070222293778496891409699843685755186673524225273830174238765956471851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5805115129642992964641 : Int) * (80658381793513378880855912817006781362744955793 : Int) * (124070222293778496891409699843685755186673524225273830174238765956471851 : Int) = (468231192482045441837722574153009697086227399914613177451909557115313 : Int) * 224263343009023971202081 * 553234517193414549877012852188041859289526036171 := rfl
  have hBridge23 : ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH3) = N3.frac (468231192482045441837722574153009697086227399914613177451909557115313) (124070222293778496891409699843685755186673524225273830174238765956471851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124070222293778496891409699843685755186673524225273830174238765956471851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (620351111468892484457048499218428775933367621126369150871193829782359255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124070222293778496891409699843685755186673524225273830174238765956471851 + (468231192482045441837722574153009697086227399914613177451909557115313 : Int) * 5) * (620351111468892484457048499218428775933367621126369150871193829782359255 : Int) = (126411378256188724100598312714450803672104661224846896061498313742048416 : Int) * 5 * 124070222293778496891409699843685755186673524225273830174238765956471851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH3)) = N3.frac (126411378256188724100598312714450803672104661224846896061498313742048416) (620351111468892484457048499218428775933367621126369150871193829782359255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (620351111468892484457048499218428775933367621126369150871193829782359255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (620351111468892484457048499218428775933367621126369150871193829782359255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126411378256188724100598312714450803672104661224846896061498313742048416 : Int) * 620351111468892484457048499218428775933367621126369150871193829782359255 = (126411378256188724100598312714450803672104661224846896061498313742048416 : Int) * 620351111468892484457048499218428775933367621126369150871193829782359255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH3)) = q11EdgeS001G004082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 2 3 q11EdgeS001G004082E0LogH3 q11EdgeS001G004082E0LogH2 q11EdgeS001G004082E0LogH3_exact hBridge32
theorem q11EdgeS001G004082E0LogH1_exact : hsum (q11EdgeS001G004082E0LogY ^ 2) 1 5 = q11EdgeS001G004082E0LogH1 := by
  have hBridge1 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt2 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge6 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge8 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E0LogH1 = N3.frac (141323511910799572918062137933278054050532281623353634078504376384064521537570654721582539785623) (417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E0LogH2 = N3.frac (126411378256188724100598312714450803672104661224846896061498313742048416) (620351111468892484457048499218428775933367621126369150871193829782359255) := rfl
  have hInt19 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (620351111468892484457048499218428775933367621126369150871193829782359255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139122014097377499636987462486461343052320409671904484041219495465558931185826131544950545609655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5805115129642992964641 : Int) * (126411378256188724100598312714450803672104661224846896061498313742048416 : Int) * (139122014097377499636987462486461343052320409671904484041219495465558931185826131544950545609655 : Int) = (733832604474024427024891815605570332737290650483050012428293639501863450581507725543998058656 : Int) * 224263343009023971202081 * 620351111468892484457048499218428775933367621126369150871193829782359255 := rfl
  have hBridge23 : ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH2) = N3.frac (733832604474024427024891815605570332737290650483050012428293639501863450581507725543998058656) (139122014097377499636987462486461343052320409671904484041219495465558931185826131544950545609655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139122014097377499636987462486461343052320409671904484041219495465558931185826131544950545609655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139122014097377499636987462486461343052320409671904484041219495465558931185826131544950545609655 + (733832604474024427024891815605570332737290650483050012428293639501863450581507725543998058656 : Int) * 3) * (417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965 : Int) = (141323511910799572918062137933278054050532281623353634078504376384064521537570654721582539785623 : Int) * 3 * 139122014097377499636987462486461343052320409671904484041219495465558931185826131544950545609655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH2)) = N3.frac (141323511910799572918062137933278054050532281623353634078504376384064521537570654721582539785623) (417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141323511910799572918062137933278054050532281623353634078504376384064521537570654721582539785623 : Int) * 417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965 = (141323511910799572918062137933278054050532281623353634078504376384064521537570654721582539785623 : Int) * 417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH2)) = q11EdgeS001G004082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 1 4 q11EdgeS001G004082E0LogH2 q11EdgeS001G004082E0LogH1 q11EdgeS001G004082E0LogH2_exact hBridge32
theorem q11EdgeS001G004082E0LogH0_exact : hsum (q11EdgeS001G004082E0LogY ^ 2) 0 6 = q11EdgeS001G004082E0LogH0 := by
  have hBridge1 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt2 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge6 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge8 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E0LogH0 = N3.frac (31473434386682326758072464212027707144026276705595936309747823404331218804353961402003723734987352197313957602469410836) (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E0LogH1 = N3.frac (141323511910799572918062137933278054050532281623353634078504376384064521537570654721582539785623) (417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965) := rfl
  have hInt19 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5805115129642992964641 : Int) * (141323511910799572918062137933278054050532281623353634078504376384064521537570654721582539785623 : Int) * (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 : Int) = (273466419055888107710127962137966217859599266393318017030443268785573961864126767987854611825399411898102355119718781 : Int) * 224263343009023971202081 * 417366042292132498910962387459384029156961229015713452123658486396676793557478394634851636828965 := rfl
  have hBridge23 : ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH1) = N3.frac (273466419055888107710127962137966217859599266393318017030443268785573961864126767987854611825399411898102355119718781) (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 + (273466419055888107710127962137966217859599266393318017030443268785573961864126767987854611825399411898102355119718781 : Int) * 1) * (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 : Int) = (31473434386682326758072464212027707144026276705595936309747823404331218804353961402003723734987352197313957602469410836 : Int) * 1 * 31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH1)) = N3.frac (31473434386682326758072464212027707144026276705595936309747823404331218804353961402003723734987352197313957602469410836) (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31473434386682326758072464212027707144026276705595936309747823404331218804353961402003723734987352197313957602469410836 : Int) * 31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 = (31473434386682326758072464212027707144026276705595936309747823404331218804353961402003723734987352197313957602469410836 : Int) * 31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082E0LogY ^ 2) * q11EdgeS001G004082E0LogH1)) = q11EdgeS001G004082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 0 5 q11EdgeS001G004082E0LogH1 q11EdgeS001G004082E0LogH0 q11EdgeS001G004082E0LogH1_exact hBridge32
theorem q11EdgeS001G004082E0LogP0_exact : (q11EdgeS001G004082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082E0LogP0 := by
  have hBridge1 : q11EdgeS001G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082E0LogP1_exact : (q11EdgeS001G004082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082E0LogP1 := by
  have hBridge1 : q11EdgeS001G004082E0LogP1 = N3.frac (5805115129642992964641) (224263343009023971202081) := rfl
  have hBridge2 : q11EdgeS001G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt4 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge8 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge10 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5805115129642992964641 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 1 * 224263343009023971202081 := rfl
  have hBridge15 : (q11EdgeS001G004082E0LogP0 * (q11EdgeS001G004082E0LogY ^ 2)) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5805115129642992964641 : Int) * 224263343009023971202081 = (5805115129642992964641 : Int) * 224263343009023971202081 := rfl
  have hBridge19 : (q11EdgeS001G004082E0LogP0 * (q11EdgeS001G004082E0LogY ^ 2)) = q11EdgeS001G004082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 0 q11EdgeS001G004082E0LogP0 q11EdgeS001G004082E0LogP1 q11EdgeS001G004082E0LogP0_exact hBridge19
theorem q11EdgeS001G004082E0LogP2_exact : (q11EdgeS001G004082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082E0LogP2 := by
  have hBridge1 : q11EdgeS001G004082E0LogP2 = N3.frac (33699361668409983015169502259955822276258881) (50294047017583140897910259289821987208138730561) := rfl
  have hBridge2 : q11EdgeS001G004082E0LogP1 = N3.frac (5805115129642992964641) (224263343009023971202081) := rfl
  have hBridge3 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt4 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge8 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge10 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge9.trans hBridge8
  have hInt11 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50294047017583140897910259289821987208138730561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5805115129642992964641 : Int) * (5805115129642992964641 : Int) * (50294047017583140897910259289821987208138730561 : Int) = (33699361668409983015169502259955822276258881 : Int) * 224263343009023971202081 * 224263343009023971202081 := rfl
  have hBridge15 : (q11EdgeS001G004082E0LogP1 * (q11EdgeS001G004082E0LogY ^ 2)) = N3.frac (33699361668409983015169502259955822276258881) (50294047017583140897910259289821987208138730561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50294047017583140897910259289821987208138730561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50294047017583140897910259289821987208138730561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33699361668409983015169502259955822276258881 : Int) * 50294047017583140897910259289821987208138730561 = (33699361668409983015169502259955822276258881 : Int) * 50294047017583140897910259289821987208138730561 := rfl
  have hBridge19 : (q11EdgeS001G004082E0LogP1 * (q11EdgeS001G004082E0LogY ^ 2)) = q11EdgeS001G004082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 1 q11EdgeS001G004082E0LogP1 q11EdgeS001G004082E0LogP2 q11EdgeS001G004082E0LogP1_exact hBridge19
theorem q11EdgeS001G004082E0LogP3_exact : (q11EdgeS001G004082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082E0LogP3 := by
  have hBridge1 : q11EdgeS001G004082E0LogP3 = N3.frac (195628674280597926241673725044233529100802991236811255804595226721) (11279111117616226990128154531244159562424865838661257288567160541497441) := rfl
  have hBridge2 : q11EdgeS001G004082E0LogP2 = N3.frac (33699361668409983015169502259955822276258881) (50294047017583140897910259289821987208138730561) := rfl
  have hBridge3 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt4 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge8 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge10 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge9.trans hBridge8
  have hInt11 : (50294047017583140897910259289821987208138730561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11279111117616226990128154531244159562424865838661257288567160541497441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33699361668409983015169502259955822276258881 : Int) * (5805115129642992964641 : Int) * (11279111117616226990128154531244159562424865838661257288567160541497441 : Int) = (195628674280597926241673725044233529100802991236811255804595226721 : Int) * 50294047017583140897910259289821987208138730561 * 224263343009023971202081 := rfl
  have hBridge15 : (q11EdgeS001G004082E0LogP2 * (q11EdgeS001G004082E0LogY ^ 2)) = N3.frac (195628674280597926241673725044233529100802991236811255804595226721) (11279111117616226990128154531244159562424865838661257288567160541497441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11279111117616226990128154531244159562424865838661257288567160541497441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11279111117616226990128154531244159562424865838661257288567160541497441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195628674280597926241673725044233529100802991236811255804595226721 : Int) * 11279111117616226990128154531244159562424865838661257288567160541497441 = (195628674280597926241673725044233529100802991236811255804595226721 : Int) * 11279111117616226990128154531244159562424865838661257288567160541497441 := rfl
  have hBridge19 : (q11EdgeS001G004082E0LogP2 * (q11EdgeS001G004082E0LogY ^ 2)) = q11EdgeS001G004082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 2 q11EdgeS001G004082E0LogP2 q11EdgeS001G004082E0LogP3 q11EdgeS001G004082E0LogP2_exact hBridge19
theorem q11EdgeS001G004082E0LogP4_exact : (q11EdgeS001G004082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082E0LogP4 := by
  have hBridge1 : q11EdgeS001G004082E0LogP4 = N3.frac (1135646976858300074036036460036316693500158816215326705057782831020417066629333331372161) (2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721) := rfl
  have hBridge2 : q11EdgeS001G004082E0LogP3 = N3.frac (195628674280597926241673725044233529100802991236811255804595226721) (11279111117616226990128154531244159562424865838661257288567160541497441) := rfl
  have hBridge3 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt4 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge8 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge10 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge9.trans hBridge8
  have hInt11 : (11279111117616226990128154531244159562424865838661257288567160541497441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195628674280597926241673725044233529100802991236811255804595226721 : Int) * (5805115129642992964641 : Int) * (2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721 : Int) = (1135646976858300074036036460036316693500158816215326705057782831020417066629333331372161 : Int) * 11279111117616226990128154531244159562424865838661257288567160541497441 * 224263343009023971202081 := rfl
  have hBridge15 : (q11EdgeS001G004082E0LogP3 * (q11EdgeS001G004082E0LogY ^ 2)) = N3.frac (1135646976858300074036036460036316693500158816215326705057782831020417066629333331372161) (2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1135646976858300074036036460036316693500158816215326705057782831020417066629333331372161 : Int) * 2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721 = (1135646976858300074036036460036316693500158816215326705057782831020417066629333331372161 : Int) * 2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721 := rfl
  have hBridge19 : (q11EdgeS001G004082E0LogP3 * (q11EdgeS001G004082E0LogY ^ 2)) = q11EdgeS001G004082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 3 q11EdgeS001G004082E0LogP3 q11EdgeS001G004082E0LogP4 q11EdgeS001G004082E0LogP3_exact hBridge19
theorem q11EdgeS001G004082E0LogP5_exact : (q11EdgeS001G004082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082E0LogP5 := by
  have hBridge1 : q11EdgeS001G004082E0LogP5 = N3.frac (6592561447293443665444122830124446800580946097193949229451281913060555613107911866004770018316151653884759201) (567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401) := rfl
  have hBridge2 : q11EdgeS001G004082E0LogP4 = N3.frac (1135646976858300074036036460036316693500158816215326705057782831020417066629333331372161) (2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721) := rfl
  have hBridge3 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt4 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge8 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge10 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge9.trans hBridge8
  have hInt11 : (2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1135646976858300074036036460036316693500158816215326705057782831020417066629333331372161 : Int) * (5805115129642992964641 : Int) * (567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401 : Int) = (6592561447293443665444122830124446800580946097193949229451281913060555613107911866004770018316151653884759201 : Int) * 2529491165406863629763408408844751691860371084943717891658536281191980567015020573544555374721 * 224263343009023971202081 := rfl
  have hBridge15 : (q11EdgeS001G004082E0LogP4 * (q11EdgeS001G004082E0LogY ^ 2)) = N3.frac (6592561447293443665444122830124446800580946097193949229451281913060555613107911866004770018316151653884759201) (567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6592561447293443665444122830124446800580946097193949229451281913060555613107911866004770018316151653884759201 : Int) * 567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401 = (6592561447293443665444122830124446800580946097193949229451281913060555613107911866004770018316151653884759201 : Int) * 567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401 := rfl
  have hBridge19 : (q11EdgeS001G004082E0LogP4 * (q11EdgeS001G004082E0LogY ^ 2)) = q11EdgeS001G004082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 4 q11EdgeS001G004082E0LogP4 q11EdgeS001G004082E0LogP5 q11EdgeS001G004082E0LogP4_exact hBridge19
theorem q11EdgeS001G004082E0LogP6_exact : (q11EdgeS001G004082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082E0LogP6 := by
  have hBridge1 : q11EdgeS001G004082E0LogP6 = N3.frac (38270578200784276554352064953215761379279565449229728971276884948163611389755278554373820870068048489349281482992568572217392411841) (127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481) := rfl
  have hBridge2 : q11EdgeS001G004082E0LogP5 = N3.frac (6592561447293443665444122830124446800580946097193949229451281913060555613107911866004770018316151653884759201) (567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401) := rfl
  have hBridge3 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hInt4 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge8 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge10 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge9.trans hBridge8
  have hInt11 : (567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6592561447293443665444122830124446800580946097193949229451281913060555613107911866004770018316151653884759201 : Int) * (5805115129642992964641 : Int) * (127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481 : Int) = (38270578200784276554352064953215761379279565449229728971276884948163611389755278554373820870068048489349281482992568572217392411841 : Int) * 567272144865935248188406113634358925930303226167320332594861457009920815317996993345743074966580959734833731769994401 * 224263343009023971202081 := rfl
  have hBridge15 : (q11EdgeS001G004082E0LogP5 * (q11EdgeS001G004082E0LogY ^ 2)) = N3.frac (38270578200784276554352064953215761379279565449229728971276884948163611389755278554373820870068048489349281482992568572217392411841) (127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38270578200784276554352064953215761379279565449229728971276884948163611389755278554373820870068048489349281482992568572217392411841 : Int) * 127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481 = (38270578200784276554352064953215761379279565449229728971276884948163611389755278554373820870068048489349281482992568572217392411841 : Int) * 127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481 := rfl
  have hBridge19 : (q11EdgeS001G004082E0LogP5 * (q11EdgeS001G004082E0LogY ^ 2)) = q11EdgeS001G004082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0LogY ^ 2) 5 q11EdgeS001G004082E0LogP5 q11EdgeS001G004082E0LogP6 q11EdgeS001G004082E0LogP5_exact hBridge19
def q11EdgeS001G004082E0LogPositive : QI := ⟨((1929470536631 : Rat) / 1099511627776), ((1929470536851 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082E0LogPositive_exact : logPos q11EdgeS001G004082E0LogArgument q11EdgeS001G004082E0LogK = q11EdgeS001G004082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082E0LogArgument q11EdgeS001G004082E0LogK q11EdgeS001G004082E0LogDown q11EdgeS001G004082E0LogUp q11EdgeS001G004082E0LogY q11EdgeS001G004082E0LogH0 q11EdgeS001G004082E0LogP6 q11EdgeS001G004082E0LogPositive
    q11EdgeS001G004082E0LogDown_exact q11EdgeS001G004082E0LogUp_exact q11EdgeS001G004082E0LogY_exact q11EdgeS001G004082E0LogH0_exact q11EdgeS001G004082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E0LogDown = N3.frac (198686600815) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G004082E0LogUp = N3.frac (794746403261) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082E0LogY = N3.frac (-76191306129) (473564507759) := rfl
  have hBridge7 : q11EdgeS001G004082E0LogH0 = N3.frac (31473434386682326758072464212027707144026276705595936309747823404331218804353961402003723734987352197313957602469410836) (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055) := rfl
  have hBridge8 : q11EdgeS001G004082E0LogP6 = N3.frac (38270578200784276554352064953215761379279565449229728971276884948163611389755278554373820870068048489349281482992568572217392411841) (127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (198686600815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198686600814 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (473564507759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473564507758 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-76191306129 : Int) * 1 < (0 : Int) * 473564507759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76191306128 rfl
  have hBridge16 : q11EdgeS001G004082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082E0LogY) = N3.frac (76191306129) (473564507759) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76191306129) (473564507759))
  have hInt18 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-76191306129 : Int) * (31473434386682326758072464212027707144026276705595936309747823404331218804353961402003723734987352197313957602469410836 : Int) * (14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 : Int) = (-2398002074286708518698307242743999798840466342096121590754382979790830836434214031253915749090364619208688555214273767363945813844 : Int) * 473564507759 * 31199967967626438650362336249889740926166677439202618292717380135545644842489834634015869123161952785415855247349692055 := rfl
  have hBridge22 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0) = N3.frac (-2398002074286708518698307242743999798840466342096121590754382979790830836434214031253915749090364619208688555214273767363945813844) (14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2398002074286708518698307242743999798840466342096121590754382979790830836434214031253915749090364619208688555214273767363945813844 : Int) * (14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 : Int) = (-4796004148573417037396614485487999597680932684192243181508765959581661672868428062507831498180729238417377110428547534727891627688 : Int) * 1 * 14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) = N3.frac (-4796004148573417037396614485487999597680932684192243181508765959581661672868428062507831498180729238417377110428547534727891627688) (14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60246094160780923250122586935485043678354474912213099764296551852087658731718786694825771087277042686530154012803220260809726884988198743112242011164079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76191306129 : Int) * (38270578200784276554352064953215761379279565449229728971276884948163611389755278554373820870068048489349281482992568572217392411841 : Int) * (60246094160780923250122586935485043678354474912213099764296551852087658731718786694825771087277042686530154012803220260809726884988198743112242011164079 : Int) = (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489 : Int) * 473564507759 * 127218347603533973079279569759462252585839641904499425584657441047060270876677084035412865737420388204532565118025205669031686494598609548481 := rfl
  have hBridge32 : ((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) = N3.frac (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489) (60246094160780923250122586935485043678354474912213099764296551852087658731718786694825771087277042686530154012803220260809726884988198743112242011164079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (473564507759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-76191306129 : Int) * (-76191306129 : Int) * (224263343009023971202081 : Int) = (5805115129642992964641 : Int) * 473564507759 * 473564507759 := rfl
  have hBridge37 : (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) = N3.frac (5805115129642992964641) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082E0LogY ^ 2) = (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogY) := pow_two q11EdgeS001G004082E0LogY
  have hBridge39 : (q11EdgeS001G004082E0LogY ^ 2) = N3.frac (5805115129642992964641) (224263343009023971202081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 224263343009023971202081 - (5805115129642992964641 : Int) * 1) * (224263343009023971202081 : Int) = (218458227879380978237440 : Int) * 1 * 224263343009023971202081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2)) = N3.frac (218458227879380978237440) (224263343009023971202081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (60246094160780923250122586935485043678354474912213099764296551852087658731718786694825771087277042686530154012803220260809726884988198743112242011164079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (224263343009023971202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (58686608299105468982054603697867800985951664669708755970100625039177739405383636683547573985271358702810891402270934377827591072332727231583448161320960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (218458227879380978237440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489 : Int) * 224263343009023971202081 * (58686608299105468982054603697867800985951664669708755970100625039177739405383636683547573985271358702810891402270934377827591072332727231583448161320960 : Int) = (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489 : Int) * 60246094160780923250122586935485043678354474912213099764296551852087658731718786694825771087277042686530154012803220260809726884988198743112242011164079 * (218458227879380978237440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))) = N3.frac (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489) (58686608299105468982054603697867800985951664669708755970100625039177739405383636683547573985271358702810891402270934377827591072332727231583448161320960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (58686608299105468982054603697867800985951664669708755970100625039177739405383636683547573985271358702810891402270934377827591072332727231583448161320960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (29343304149552734491027301848933900492975832334854377985050312519588869702691818341773786992635679351405445701135467188913795536166363615791724080660480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489 : Int) * (29343304149552734491027301848933900492975832334854377985050312519588869702691818341773786992635679351405445701135467188913795536166363615791724080660480 : Int) = (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489 : Int) * 1 * 58686608299105468982054603697867800985951664669708755970100625039177739405383636683547573985271358702810891402270934377827591072332727231583448161320960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2)))) = N3.frac (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489) (29343304149552734491027301848933900492975832334854377985050312519588869702691818341773786992635679351405445701135467188913795536166363615791724080660480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G004082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G004082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G004082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((794746403261 : Int) * 274877906944 - (198686600815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G004082E0LogUp - q11EdgeS001G004082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794746403260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (198686600815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (794746403260 : Int) = (1 : Int) * 1099511627776 * (198686600815 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082E0LogUp - q11EdgeS001G004082E0LogDown) / q11EdgeS001G004082E0LogDown) = N3.frac (1) (794746403260) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29343304149552734491027301848933900492975832334854377985050312519588869702691818341773786992635679351405445701135467188913795536166363615791724080660480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4796004148573417037396614485487999597680932684192243181508765959581661672868428062507831498180729238417377110428547534727891627688 : Int) * 29343304149552734491027301848933900492975832334854377985050312519588869702691818341773786992635679351405445701135467188913795536166363615791724080660480 - (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489 : Int) * 14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745) * (322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280 : Int) = (-104772656752025547246184587319986308707325885800753962418354370759458812969793736230298403714427346904257891860180329171762485264448359611083282724432251 : Int) * 14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 * 29343304149552734491027301848933900492975832334854377985050312519588869702691818341773786992635679351405445701135467188913795536166363615791724080660480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))))) = N3.frac (-104772656752025547246184587319986308707325885800753962418354370759458812969793736230298403714427346904257891860180329171762485264448359611083282724432251) (322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-104772656752025547246184587319986308707325885800753962418354370759458812969793736230298403714427346904257891860180329171762485264448359611083282724432251 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280) * (30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 : Int) = (54018200402637802952913889444259388984400281744679700595397551370012117221925031715860790007596685751769354668823443257958569848260382660544378191376887150597652168053 : Int) * 322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))))) + ((q11EdgeS001G004082E0LogK : Rat) * L2.lo)) = N3.frac (54018200402637802952913889444259388984400281744679700595397551370012117221925031715860790007596685751769354668823443257958569848260382660544378191376887150597652168053) (30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29343304149552734491027301848933900492975832334854377985050312519588869702691818341773786992635679351405445701135467188913795536166363615791724080660480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4796004148573417037396614485487999597680932684192243181508765959581661672868428062507831498180729238417377110428547534727891627688 : Int) * 29343304149552734491027301848933900492975832334854377985050312519588869702691818341773786992635679351405445701135467188913795536166363615791724080660480 + (2915885339429788842842435488093754138236504648616353687298257389107046011775035562729964357814763815513627101476877899117839789588699275473489 : Int) * 14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745) * (322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280 : Int) = (-104772656687876069778729232777452727969263294759550860148794589638897150409438723971247621334368131032333087918880532939271171483855884240131898664015493 : Int) * 14775197472685582067053052073172277179724159364284518581254675098393757998709935626419034978704757116462658444325154107366308154745 * 29343304149552734491027301848933900492975832334854377985050312519588869702691818341773786992635679351405445701135467188913795536166363615791724080660480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))))) = N3.frac (-104772656687876069778729232777452727969263294759550860148794589638897150409438723971247621334368131032333087918880532939271171483855884240131898664015493) (322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794746403260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (64555269129016015880260064067654581084546831136679631567110687543095513345922000351902331383798494573091980542498027815610350179565999954741792977453056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-104772656687876069778729232777452727969263294759550860148794589638897150409438723971247621334368131032333087918880532939271171483855884240131898664015493 : Int) * 794746403260 + (1 : Int) * 322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280) * (64555269129016015880260064067654581084546831136679631567110687543095513345922000351902331383798494573091980542498027815610350179565999954741792977453056 : Int) = (-20954531337493986448626324727306587913531046242200396184932429405865070852198520125148727359730285369570083838809923699888032986459114939268763243562113 : Int) * 322776345645080079401300320338272905422734155683398157835553437715477566729610001759511656918992472865459902712490139078051750897829999773708964887265280 * 794746403260 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))))) + ((q11EdgeS001G004082E0LogUp - q11EdgeS001G004082E0LogDown) / q11EdgeS001G004082E0LogDown)) = N3.frac (-20954531337493986448626324727306587913531046242200396184932429405865070852198520125148727359730285369570083838809923699888032986459114939268763243562113) (64555269129016015880260064067654581084546831136679631567110687543095513345922000351902331383798494573091980542498027815610350179565999954741792977453056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (64555269129016015880260064067654581084546831136679631567110687543095513345922000351902331383798494573091980542498027815610350179565999954741792977453056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20954531337493986448626324727306587913531046242200396184932429405865070852198520125148727359730285369570083838809923699888032986459114939268763243562113 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 64555269129016015880260064067654581084546831136679631567110687543095513345922000351902331383798494573091980542498027815610350179565999954741792977453056) * (30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 : Int) = (54018200408794306153828395662252992631429639230524007561221719212608519693687478683720172600366761555686858754067401549099955884207253019199699480374077244527050408587 : Int) * 64555269129016015880260064067654581084546831136679631567110687543095513345922000351902331383798494573091980542498027815610350179565999954741792977453056 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))))) + ((q11EdgeS001G004082E0LogUp - q11EdgeS001G004082E0LogDown) / q11EdgeS001G004082E0LogDown)) + ((q11EdgeS001G004082E0LogK : Rat) * L2.hi)) = N3.frac (54018200408794306153828395662252992631429639230524007561221719212608519693687478683720172600366761555686858754067401549099955884207253019199699480374077244527050408587) (30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929470536631 : Int) * 30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 ≤ (54018200402637802952913889444259388984400281744679700595397551370012117221925031715860790007596685751769354668823443257958569848260382660544378191376887150597652168053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653927128175656887970432557962421914093346941097170217610087585780700067203500043789810056207987637258077954109953177108416207364594151023256089482986539809534640128 rfl
  have hInt115 : (54018200402637802952913889444259388984400281744679700595397551370012117221925031715860790007596685751769354668823443257958569848260382660544378191376887150597652168053 : Int) * 1099511627776 < ((1929470536631 : Int)+1) * 30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28128423950342264502687022918633733769684858518821629929976109095764325446408293642076703855896854821987594530525413174787083107690299321048292838517013460190465359871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))))) + ((q11EdgeS001G004082E0LogK : Rat) * L2.lo))) = N3.frac (1929470536631) 1099511627776 := root129_rdn_cert (1929470536631 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929470536851 : Int)-1) * 30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 < (54018200408794306153828395662252992631429639230524007561221719212608519693687478683720172600366761555686858754067401549099955884207253019199699480374077244527050408587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30465896778413975891408329884823323286751180914826323910037646256578053806165991690008639373494203448170246581281403456733543708300164756921039723897982009498258112511 rfl
  have hInt119 : (54018200408794306153828395662252992631429639230524007561221719212608519693687478683720172600366761555686858754067401549099955884207253019199699480374077244527050408587 : Int) * 1099511627776 ≤ (1929470536851 : Int) * 30782351078517921390657455476596155683778205459918800147586196681545025513611793685866513912104842459245672484635366351895499315054893472071548928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316454300103945499249125591772832397027024545092476237548550424966971707445801995857874538610639011075425903353962895161955606754728715150509204102017990501741887488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))))) + ((q11EdgeS001G004082E0LogUp - q11EdgeS001G004082E0LogDown) / q11EdgeS001G004082E0LogDown)) + ((q11EdgeS001G004082E0LogK : Rat) * L2.hi))) = N3.frac (1929470536851) 1099511627776 := root129_rup_cert (1929470536851 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082E0LogPositive.lo = N3.frac (1929470536631) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G004082E0LogPositive.hi = N3.frac (1929470536851) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929470536631 : Int) * 1099511627776 = (1929470536631 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))))) + ((q11EdgeS001G004082E0LogK : Rat) * L2.lo))) = q11EdgeS001G004082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929470536851 : Int) * 1099511627776 = (1929470536851 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082E0LogY * q11EdgeS001G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E0LogY) * q11EdgeS001G004082E0LogP6) / ((1 : Rat) - (q11EdgeS001G004082E0LogY ^ 2))))) + ((q11EdgeS001G004082E0LogUp - q11EdgeS001G004082E0LogDown) / q11EdgeS001G004082E0LogDown)) + ((q11EdgeS001G004082E0LogK : Rat) * L2.hi))) = q11EdgeS001G004082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082E0LogValue : QI := ⟨((1929470536631 : Rat) / 1099511627776), ((1929470536851 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082E0LogValue_exact : logI q11EdgeS001G004082E0LogArgument = q11EdgeS001G004082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082E0LogArgument q11EdgeS001G004082E0LogK q11EdgeS001G004082E0LogPositive q11EdgeS001G004082E0LogValue q11EdgeS001G004082E0LogK_exact q11EdgeS001G004082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E0LogArgument = N3.frac (566018748636773483045937463484619491830321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (566018748636773483045937463484619491830321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566018748636773483045937463484619491830320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082E0LogPositive.lo = N3.frac (1929470536631) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082E0LogPositive.hi = N3.frac (1929470536851) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G004082E0LogValue.lo = N3.frac (1929470536631) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082E0LogValue.hi = N3.frac (1929470536851) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929470536631 : Int) * 1099511627776 = (1929470536631 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082E0LogPositive.lo = q11EdgeS001G004082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1929470536851 : Int) * 1099511627776 = (1929470536851 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G004082E0LogPositive.hi = q11EdgeS001G004082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082E0AtanMagnitude : Rat := ((751945278600549850361 : Rat) / 24434537587500000000)
def q11EdgeS001G004082E0AtanReduced : Rat := ((24434537587500000000 : Rat) / 751945278600549850361)
def q11EdgeS001G004082E0AtanRatio : Rat := ((24434537587500000000 : Rat) / 751945278600549850361)
def q11EdgeS001G004082E0AtanDown : Rat := ((35728741121 : Rat) / 1099511627776)
def q11EdgeS001G004082E0AtanUp : Rat := ((17864370561 : Rat) / 549755813888)
def q11EdgeS001G004082E0AtanIndex : Nat := 0
theorem q11EdgeS001G004082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082E0AtanArgument = q11EdgeS001G004082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082E0AtanArgument = N3.frac (751945278600549850361) (24434537587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (0 : Int) * 24434537587500000000 ≤ (751945278600549850361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751945278600549850361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082E0AtanMagnitude = N3.frac (751945278600549850361) (24434537587500000000) := rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751945278600549850361 : Int) * 24434537587500000000 = (751945278600549850361 : Int) * 24434537587500000000 := rfl
  have hBridge11 : q11EdgeS001G004082E0AtanArgument = q11EdgeS001G004082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082E0AtanMagnitude = q11EdgeS001G004082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G004082E0AtanMagnitude = N3.frac (751945278600549850361) (24434537587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (1 : Int) * 24434537587500000000 < (751945278600549850361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727510741013049850360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24434537587500000000 * (751945278600549850361 : Int) = (24434537587500000000 : Int) * 1 * (751945278600549850361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082E0AtanMagnitude) = N3.frac (24434537587500000000) (751945278600549850361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082E0AtanReduced = N3.frac (24434537587500000000) (751945278600549850361) := rfl
  have hInt14 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24434537587500000000 : Int) * 751945278600549850361 = (24434537587500000000 : Int) * 751945278600549850361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082E0AtanMagnitude) = q11EdgeS001G004082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082E0AtanIndex_exact : atIdx q11EdgeS001G004082E0AtanReduced = q11EdgeS001G004082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G004082E0AtanReduced = N3.frac (24434537587500000000) (751945278600549850361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751945278600549850361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751945278600549850360 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24434537587500000000 : Int) * 8 < (1 : Int) * 751945278600549850361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556468977900549850360 rfl
  have hBridge13 : q11EdgeS001G004082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082E0AtanIndex]
theorem q11EdgeS001G004082E0AtanRatio_exact : (q11EdgeS001G004082E0AtanReduced - (q11EdgeS001G004082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082E0AtanReduced * ((q11EdgeS001G004082E0AtanIndex : Rat) / 4)) = q11EdgeS001G004082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G004082E0AtanReduced = N3.frac (24434537587500000000) (751945278600549850361) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24434537587500000000 : Int) * 1 - (0 : Int) * 751945278600549850361) * (751945278600549850361 : Int) = (24434537587500000000 : Int) * 751945278600549850361 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082E0AtanReduced - ((q11EdgeS001G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (24434537587500000000) (751945278600549850361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24434537587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751945278600549850361 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082E0AtanReduced * ((q11EdgeS001G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082E0AtanReduced * ((q11EdgeS001G004082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24434537587500000000 : Int) * 1 * (751945278600549850361 : Int) = (24434537587500000000 : Int) * 751945278600549850361 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082E0AtanReduced - ((q11EdgeS001G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082E0AtanReduced * ((q11EdgeS001G004082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24434537587500000000) (751945278600549850361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082E0AtanRatio = N3.frac (24434537587500000000) (751945278600549850361) := rfl
  have hInt35 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751945278600549850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24434537587500000000 : Int) * 751945278600549850361 = (24434537587500000000 : Int) * 751945278600549850361 := rfl
  have hBridge38 : ((q11EdgeS001G004082E0AtanReduced - ((q11EdgeS001G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082E0AtanReduced * ((q11EdgeS001G004082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082E0AtanDown_exact : rdn q11EdgeS001G004082E0AtanRatio = q11EdgeS001G004082E0AtanDown := by
  have hBridge1 : q11EdgeS001G004082E0AtanRatio = N3.frac (24434537587500000000) (751945278600549850361) := rfl
  have hInt2 : 0 < (751945278600549850361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35728741121 : Int) * 751945278600549850361 ≤ (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 508714258596542605319 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 < ((35728741121 : Int)+1) * 751945278600549850361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243231020004007245041 rfl
  have hBridge5 : (rdn q11EdgeS001G004082E0AtanRatio) = N3.frac (35728741121) 1099511627776 := root129_rdn_cert (35728741121 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35728741121 : Int) * 1099511627776 = (35728741121 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082E0AtanRatio) = q11EdgeS001G004082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082E0AtanUp_exact : rup q11EdgeS001G004082E0AtanRatio = q11EdgeS001G004082E0AtanUp := by
  have hBridge1 : q11EdgeS001G004082E0AtanRatio = N3.frac (24434537587500000000) (751945278600549850361) := rfl
  have hInt2 : 0 < (751945278600549850361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35728741122 : Int)-1) * 751945278600549850361 < (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508714258596542605318 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 ≤ (35728741122 : Int) * 751945278600549850361 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243231020004007245042 rfl
  have hBridge5 : (rup q11EdgeS001G004082E0AtanRatio) = N3.frac (35728741122) 1099511627776 := root129_rup_cert (35728741122 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082E0AtanUp = N3.frac (17864370561) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35728741122 : Int) * 549755813888 = (17864370561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082E0AtanRatio) = q11EdgeS001G004082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082E0AtanH0 : Rat := ((8944348506896552018401628998584742615593140537536268645161707891695147937248285538945765375882682065263493955908314489271493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G004082E0AtanH1 : Rat := ((2465503173304770955356693048973933531357497671224964330061118571340146555191345714257234019548465467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G004082E0AtanH2 : Rat := ((1223502267241643050319327237685831724078710832471690402762268264335386884293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G004082E0AtanH3 : Rat := ((144569934837522348817009039306856636337346078815295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G004082E0AtanH4 : Rat := ((13286695129282097994738167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G004082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082E0AtanP1 : Rat := ((1276542942091436336641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G004082E0AtanP2 : Rat := ((1629561883003460184371169679302326279162881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G004082E0AtanP3 : Rat := ((2080205720449298028848681603983790293538116924611860130787422721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G004082E0AtanP4 : Rat := ((2655471930537782858118832839908692362415077064071115605531911038042870254326128220161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G004082E0AtanP5 : Rat := ((3389823950849927597241562340647969899222169955077954974512181643857363896124315587997995800202771359219201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G004082E0AtanP6 : Rat := ((4327255839389983059393373692859021438656788039857733658570339108935411951866198913432283724184398550671662445492062001547043841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G004082E0AtanH6_exact : hsum (-q11EdgeS001G004082E0AtanDown ^ 2) 6 0 = q11EdgeS001G004082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge8 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (-1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082E0AtanH5_exact : hsum (-q11EdgeS001G004082E0AtanDown ^ 2) 5 1 = q11EdgeS001G004082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge8 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (-1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1276542942091436336641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH6)) = q11EdgeS001G004082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E0AtanDown ^ 2) 5 0 q11EdgeS001G004082E0AtanH6 q11EdgeS001G004082E0AtanH5 q11EdgeS001G004082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_64d1d0b9bd345231 : q11EdgeS001G004082E0AtanH4 = N3.frac (13286695129282097994738167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanH4_exact : hsum (-q11EdgeS001G004082E0AtanDown ^ 2) 4 2 = q11EdgeS001G004082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge8 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (-1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E0AtanH4 = N3.frac (13286695129282097994738167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64d1d0b9bd345231
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1276542942091436336641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1276542942091436336641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH5) = N3.frac (-1276542942091436336641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1276542942091436336641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286695129282097994738167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH5)) = N3.frac (13286695129282097994738167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286695129282097994738167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286695129282097994738167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH5)) = q11EdgeS001G004082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E0AtanDown ^ 2) 4 1 q11EdgeS001G004082E0AtanH5 q11EdgeS001G004082E0AtanH4 q11EdgeS001G004082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7a4b6d8f304d207a : q11EdgeS001G004082E0AtanH3 = N3.frac (144569934837522348817009039306856636337346078815295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanH3_exact : hsum (-q11EdgeS001G004082E0AtanDown ^ 2) 3 3 = q11EdgeS001G004082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge8 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (-1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E0AtanH3 = N3.frac (144569934837522348817009039306856636337346078815295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a4b6d8f304d207a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E0AtanH4 = N3.frac (13286695129282097994738167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64d1d0b9bd345231
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1276542942091436336641 : Int) * (13286695129282097994738167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16961036891005726450822733150768944084463277047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH4) = N3.frac (-16961036891005726450822733150768944084463277047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16961036891005726450822733150768944084463277047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144569934837522348817009039306856636337346078815295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH4)) = N3.frac (144569934837522348817009039306856636337346078815295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144569934837522348817009039306856636337346078815295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144569934837522348817009039306856636337346078815295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH4)) = q11EdgeS001G004082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E0AtanDown ^ 2) 3 2 q11EdgeS001G004082E0AtanH4 q11EdgeS001G004082E0AtanH3 q11EdgeS001G004082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_76549dca3b014bff : q11EdgeS001G004082E0AtanH2 = N3.frac (1223502267241643050319327237685831724078710832471690402762268264335386884293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanH2_exact : hsum (-q11EdgeS001G004082E0AtanDown ^ 2) 2 4 = q11EdgeS001G004082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge8 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (-1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E0AtanH2 = N3.frac (1223502267241643050319327237685831724078710832471690402762268264335386884293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76549dca3b014bff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E0AtanH3 = N3.frac (144569934837522348817009039306856636337346078815295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a4b6d8f304d207a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1276542942091436336641 : Int) * (144569934837522348817009039306856636337346078815295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-184549729955458016379586065802161477947101612622707043200966632079724095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH3) = N3.frac (-184549729955458016379586065802161477947101612622707043200966632079724095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-184549729955458016379586065802161477947101612622707043200966632079724095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223502267241643050319327237685831724078710832471690402762268264335386884293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH3)) = N3.frac (1223502267241643050319327237685831724078710832471690402762268264335386884293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223502267241643050319327237685831724078710832471690402762268264335386884293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223502267241643050319327237685831724078710832471690402762268264335386884293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH3)) = q11EdgeS001G004082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E0AtanDown ^ 2) 2 3 q11EdgeS001G004082E0AtanH3 q11EdgeS001G004082E0AtanH2 q11EdgeS001G004082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fde59e8897f6b2b8 : q11EdgeS001G004082E0AtanH1 = N3.frac (2465503173304770955356693048973933531357497671224964330061118571340146555191345714257234019548465467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanH1_exact : hsum (-q11EdgeS001G004082E0AtanDown ^ 2) 1 5 = q11EdgeS001G004082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge8 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (-1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E0AtanH1 = N3.frac (2465503173304770955356693048973933531357497671224964330061118571340146555191345714257234019548465467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fde59e8897f6b2b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E0AtanH2 = N3.frac (1223502267241643050319327237685831724078710832471690402762268264335386884293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76549dca3b014bff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1276542942091436336641 : Int) * (1223502267241643050319327237685831724078710832471690402762268264335386884293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1561853183880189809557021651899161008626052096969619227714485694517228085294121019287190863279813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH2) = N3.frac (-1561853183880189809557021651899161008626052096969619227714485694517228085294121019287190863279813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1561853183880189809557021651899161008626052096969619227714485694517228085294121019287190863279813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465503173304770955356693048973933531357497671224964330061118571340146555191345714257234019548465467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH2)) = N3.frac (2465503173304770955356693048973933531357497671224964330061118571340146555191345714257234019548465467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465503173304770955356693048973933531357497671224964330061118571340146555191345714257234019548465467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465503173304770955356693048973933531357497671224964330061118571340146555191345714257234019548465467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH2)) = q11EdgeS001G004082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E0AtanDown ^ 2) 1 4 q11EdgeS001G004082E0AtanH2 q11EdgeS001G004082E0AtanH1 q11EdgeS001G004082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4f42d10189399e0 : q11EdgeS001G004082E0AtanH0 = N3.frac (8944348506896552018401628998584742615593140537536268645161707891695147937248285538945765375882682065263493955908314489271493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanH0_exact : hsum (-q11EdgeS001G004082E0AtanDown ^ 2) 0 6 = q11EdgeS001G004082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge8 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (-1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E0AtanH0 = N3.frac (8944348506896552018401628998584742615593140537536268645161707891695147937248285538945765375882682065263493955908314489271493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4f42d10189399e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E0AtanH1 = N3.frac (2465503173304770955356693048973933531357497671224964330061118571340146555191345714257234019548465467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fde59e8897f6b2b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1276542942091436336641 : Int) * (2465503173304770955356693048973933531357497671224964330061118571340146555191345714257234019548465467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3147320674586244756130932405693528959290034616990826796526778718196073040069200445955773232995520661910534977255575276347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH1) = N3.frac (-3147320674586244756130932405693528959290034616990826796526778718196073040069200445955773232995520661910534977255575276347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3147320674586244756130932405693528959290034616990826796526778718196073040069200445955773232995520661910534977255575276347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944348506896552018401628998584742615593140537536268645161707891695147937248285538945765375882682065263493955908314489271493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH1)) = N3.frac (8944348506896552018401628998584742615593140537536268645161707891695147937248285538945765375882682065263493955908314489271493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944348506896552018401628998584742615593140537536268645161707891695147937248285538945765375882682065263493955908314489271493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944348506896552018401628998584742615593140537536268645161707891695147937248285538945765375882682065263493955908314489271493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082E0AtanDown ^ 2)) * q11EdgeS001G004082E0AtanH1)) = q11EdgeS001G004082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E0AtanDown ^ 2) 0 5 q11EdgeS001G004082E0AtanH1 q11EdgeS001G004082E0AtanH0 q11EdgeS001G004082E0AtanH1_exact hBridge33
theorem q11EdgeS001G004082E0AtanP0_exact : (q11EdgeS001G004082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8a25f6ca79bf1434 : q11EdgeS001G004082E0AtanP1 = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanP1_exact : (q11EdgeS001G004082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G004082E0AtanP1 = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a25f6ca79bf1434
  have hBridge2 : q11EdgeS001G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge10 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1276542942091436336641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E0AtanP0 * (q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1276542942091436336641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1276542942091436336641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E0AtanP0 * (q11EdgeS001G004082E0AtanDown ^ 2)) = q11EdgeS001G004082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0AtanDown ^ 2) 0 q11EdgeS001G004082E0AtanP0 q11EdgeS001G004082E0AtanP1 q11EdgeS001G004082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c76a9642779604a : q11EdgeS001G004082E0AtanP2 = N3.frac (1629561883003460184371169679302326279162881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanP2_exact : (q11EdgeS001G004082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G004082E0AtanP2 = N3.frac (1629561883003460184371169679302326279162881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c76a9642779604a
  have hBridge2 : q11EdgeS001G004082E0AtanP1 = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a25f6ca79bf1434
  have hBridge3 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge10 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1276542942091436336641 : Int) * (1276542942091436336641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1629561883003460184371169679302326279162881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E0AtanP1 * (q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (1629561883003460184371169679302326279162881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1629561883003460184371169679302326279162881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1629561883003460184371169679302326279162881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E0AtanP1 * (q11EdgeS001G004082E0AtanDown ^ 2)) = q11EdgeS001G004082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0AtanDown ^ 2) 1 q11EdgeS001G004082E0AtanP1 q11EdgeS001G004082E0AtanP2 q11EdgeS001G004082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_088482d8e2f4a1e9 : q11EdgeS001G004082E0AtanP3 = N3.frac (2080205720449298028848681603983790293538116924611860130787422721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanP3_exact : (q11EdgeS001G004082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G004082E0AtanP3 = N3.frac (2080205720449298028848681603983790293538116924611860130787422721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_088482d8e2f4a1e9
  have hBridge2 : q11EdgeS001G004082E0AtanP2 = N3.frac (1629561883003460184371169679302326279162881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c76a9642779604a
  have hBridge3 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge10 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1629561883003460184371169679302326279162881 : Int) * (1276542942091436336641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2080205720449298028848681603983790293538116924611860130787422721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E0AtanP2 * (q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (2080205720449298028848681603983790293538116924611860130787422721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2080205720449298028848681603983790293538116924611860130787422721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2080205720449298028848681603983790293538116924611860130787422721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E0AtanP2 * (q11EdgeS001G004082E0AtanDown ^ 2)) = q11EdgeS001G004082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0AtanDown ^ 2) 2 q11EdgeS001G004082E0AtanP2 q11EdgeS001G004082E0AtanP3 q11EdgeS001G004082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4ad8900d99f62dc : q11EdgeS001G004082E0AtanP4 = N3.frac (2655471930537782858118832839908692362415077064071115605531911038042870254326128220161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanP4_exact : (q11EdgeS001G004082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G004082E0AtanP4 = N3.frac (2655471930537782858118832839908692362415077064071115605531911038042870254326128220161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4ad8900d99f62dc
  have hBridge2 : q11EdgeS001G004082E0AtanP3 = N3.frac (2080205720449298028848681603983790293538116924611860130787422721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_088482d8e2f4a1e9
  have hBridge3 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge10 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2080205720449298028848681603983790293538116924611860130787422721 : Int) * (1276542942091436336641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2655471930537782858118832839908692362415077064071115605531911038042870254326128220161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E0AtanP3 * (q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (2655471930537782858118832839908692362415077064071115605531911038042870254326128220161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2655471930537782858118832839908692362415077064071115605531911038042870254326128220161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2655471930537782858118832839908692362415077064071115605531911038042870254326128220161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E0AtanP3 * (q11EdgeS001G004082E0AtanDown ^ 2)) = q11EdgeS001G004082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0AtanDown ^ 2) 3 q11EdgeS001G004082E0AtanP3 q11EdgeS001G004082E0AtanP4 q11EdgeS001G004082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ca270e617cbfa700 : q11EdgeS001G004082E0AtanP5 = N3.frac (3389823950849927597241562340647969899222169955077954974512181643857363896124315587997995800202771359219201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanP5_exact : (q11EdgeS001G004082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G004082E0AtanP5 = N3.frac (3389823950849927597241562340647969899222169955077954974512181643857363896124315587997995800202771359219201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca270e617cbfa700
  have hBridge2 : q11EdgeS001G004082E0AtanP4 = N3.frac (2655471930537782858118832839908692362415077064071115605531911038042870254326128220161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4ad8900d99f62dc
  have hBridge3 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge10 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2655471930537782858118832839908692362415077064071115605531911038042870254326128220161 : Int) * (1276542942091436336641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3389823950849927597241562340647969899222169955077954974512181643857363896124315587997995800202771359219201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E0AtanP4 * (q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (3389823950849927597241562340647969899222169955077954974512181643857363896124315587997995800202771359219201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3389823950849927597241562340647969899222169955077954974512181643857363896124315587997995800202771359219201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3389823950849927597241562340647969899222169955077954974512181643857363896124315587997995800202771359219201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E0AtanP4 * (q11EdgeS001G004082E0AtanDown ^ 2)) = q11EdgeS001G004082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0AtanDown ^ 2) 4 q11EdgeS001G004082E0AtanP4 q11EdgeS001G004082E0AtanP5 q11EdgeS001G004082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5f66e6762351d233 : q11EdgeS001G004082E0AtanP6 = N3.frac (4327255839389983059393373692859021438656788039857733658570339108935411951866198913432283724184398550671662445492062001547043841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanP6_exact : (q11EdgeS001G004082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G004082E0AtanP6 = N3.frac (4327255839389983059393373692859021438656788039857733658570339108935411951866198913432283724184398550671662445492062001547043841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f66e6762351d233
  have hBridge2 : q11EdgeS001G004082E0AtanP5 = N3.frac (3389823950849927597241562340647969899222169955077954974512181643857363896124315587997995800202771359219201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca270e617cbfa700
  have hBridge3 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35728741121 : Int) * (35728741121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1276542942091436336641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E0AtanDown ^ 2) = (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanDown) := pow_two q11EdgeS001G004082E0AtanDown
  have hBridge10 : (q11EdgeS001G004082E0AtanDown ^ 2) = N3.frac (1276542942091436336641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3389823950849927597241562340647969899222169955077954974512181643857363896124315587997995800202771359219201 : Int) * (1276542942091436336641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4327255839389983059393373692859021438656788039857733658570339108935411951866198913432283724184398550671662445492062001547043841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E0AtanP5 * (q11EdgeS001G004082E0AtanDown ^ 2)) = N3.frac (4327255839389983059393373692859021438656788039857733658570339108935411951866198913432283724184398550671662445492062001547043841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4327255839389983059393373692859021438656788039857733658570339108935411951866198913432283724184398550671662445492062001547043841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4327255839389983059393373692859021438656788039857733658570339108935411951866198913432283724184398550671662445492062001547043841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E0AtanP5 * (q11EdgeS001G004082E0AtanDown ^ 2)) = q11EdgeS001G004082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E0AtanDown ^ 2) 5 q11EdgeS001G004082E0AtanP5 q11EdgeS001G004082E0AtanP6 q11EdgeS001G004082E0AtanP5_exact hBridge19
def q11EdgeS001G004082E0AtanSeries : QI := ⟨((5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Rat) / (45045 * 2 ^ 520)), ((5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082E0AtanShifted : QI := ⟨((5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Rat) / (45045 * 2 ^ 520)), ((5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082E0AtanPositive : QI := ⟨((4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G004082E0AtanValue : QI := ⟨((1691392652797 : Rat) / 1099511627776), ((1691392652799 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3c149e74a022e5b0 : q11EdgeS001G004082E0AtanSeries.lo = N3.frac (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_216199fada3fe6e6 : q11EdgeS001G004082E0AtanSeries.hi = N3.frac (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanSeries_exact : atser q11EdgeS001G004082E0AtanRatio = q11EdgeS001G004082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082E0AtanRatio q11EdgeS001G004082E0AtanDown q11EdgeS001G004082E0AtanUp q11EdgeS001G004082E0AtanH0 q11EdgeS001G004082E0AtanP6 q11EdgeS001G004082E0AtanSeries
    q11EdgeS001G004082E0AtanDown_exact q11EdgeS001G004082E0AtanUp_exact q11EdgeS001G004082E0AtanH0_exact q11EdgeS001G004082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E0AtanDown = N3.frac (35728741121) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082E0AtanUp = N3.frac (17864370561) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082E0AtanH0 = N3.frac (8944348506896552018401628998584742615593140537536268645161707891695147937248285538945765375882682065263493955908314489271493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4f42d10189399e0
  have hBridge7 : q11EdgeS001G004082E0AtanP6 = N3.frac (4327255839389983059393373692859021438656788039857733658570339108935411951866198913432283724184398550671662445492062001547043841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f66e6762351d233
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35728741121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35728741121 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35728741121 : Int) * (8944348506896552018401628998584742615593140537536268645161707891695147937248285538945765375882682065263493955908314489271493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (319570312298909790192981830695120744292943736129004125571292070444598646501741147122081214374117604376949002202596356798634505282163653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanH0) = N3.frac (319570312298909790192981830695120744292943736129004125571292070444598646501741147122081214374117604376949002202596356798634505282163653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35728741121 : Int) * (4327255839389983059393373692859021438656788039857733658570339108935411951866198913432283724184398550671662445492062001547043841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (154607403649900259289641415974971743331157361845445995556827848992335151537716733808313554745206142684035428185683656713755430897926485761 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanP6) = N3.frac (154607403649900259289641415974971743331157361845445995556827848992335151537716733808313554745206142684035428185683656713755430897926485761) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (154607403649900259289641415974971743331157361845445995556827848992335151537716733808313554745206142684035428185683656713755430897926485761 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (154607403649900259289641415974971743331157361845445995556827848992335151537716733808313554745206142684035428185683656713755430897926485761 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanP6) / (13 : Rat)) = N3.frac (154607403649900259289641415974971743331157361845445995556827848992335151537716733808313554745206142684035428185683656713755430897926485761) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((319570312298909790192981830695120744292943736129004125571292070444598646501741147122081214374117604376949002202596356798634505282163653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (154607403649900259289641415974971743331157361845445995556827848992335151537716733808313554745206142684035428185683656713755430897926485761 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanH0) - ((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanP6) / (13 : Rat))) = N3.frac (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((319570312298909790192981830695120744292943736129004125571292070444598646501741147122081214374117604376949002202596356798634505282163653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (154607403649900259289641415974971743331157361845445995556827848992335151537716733808313554745206142684035428185683656713755430897926485761 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5022378422366012867461268168037409166269780674106000239465299464062662671377825176484925705933990080607107710295182846081083578783758671534297302979862956833929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanH0) + ((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanP6) / (13 : Rat))) = N3.frac (5022378422366012867461268168037409166269780674106000239465299464062662671377825176484925705933990080607107710295182846081083578783758671534297302979862956833929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17864370561 : Int) * 1099511627776 - (35728741121 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G004082E0AtanUp - q11EdgeS001G004082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5022378422366012867461268168037409166269780674106000239465299464062662671377825176484925705933990080607107710295182846081083578783758671534297302979862956833929 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanH0) + ((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G004082E0AtanUp - q11EdgeS001G004082E0AtanDown)) = N3.frac (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082E0AtanSeries.lo = N3.frac (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c149e74a022e5b0
  have hBridge52 : q11EdgeS001G004082E0AtanSeries.hi = N3.frac (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216199fada3fe6e6
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanH0) - ((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanP6) / (13 : Rat))) = q11EdgeS001G004082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanH0) + ((q11EdgeS001G004082E0AtanDown * q11EdgeS001G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G004082E0AtanUp - q11EdgeS001G004082E0AtanDown)) = q11EdgeS001G004082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e29112462332133e : q11EdgeS001G004082E0AtanShifted.lo = N3.frac (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50df908146c89c72 : q11EdgeS001G004082E0AtanShifted.hi = N3.frac (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanShifted_exact : atanS q11EdgeS001G004082E0AtanReduced = q11EdgeS001G004082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082E0AtanReduced q11EdgeS001G004082E0AtanRatio q11EdgeS001G004082E0AtanIndex q11EdgeS001G004082E0AtanSeries q11EdgeS001G004082E0AtanShifted
    q11EdgeS001G004082E0AtanIndex_exact q11EdgeS001G004082E0AtanRatio_exact q11EdgeS001G004082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E0AtanSeries.lo = N3.frac (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c149e74a022e5b0
  have hBridge5 : q11EdgeS001G004082E0AtanSeries.hi = N3.frac (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216199fada3fe6e6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082E0AtanSeries.lo) = N3.frac (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082E0AtanSeries.hi) = N3.frac (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082E0AtanShifted.lo = N3.frac (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e29112462332133e
  have hBridge17 : q11EdgeS001G004082E0AtanShifted.hi = N3.frac (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50df908146c89c72
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082E0AtanSeries.lo) = q11EdgeS001G004082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082E0AtanSeries.hi) = q11EdgeS001G004082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e2a93313797940df : q11EdgeS001G004082E0AtanPositive.lo = N3.frac (4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52c4975d4ff9efd0 : q11EdgeS001G004082E0AtanPositive.hi = N3.frac (4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E0AtanPositive_exact : atanP q11EdgeS001G004082E0AtanMagnitude = q11EdgeS001G004082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082E0AtanMagnitude q11EdgeS001G004082E0AtanReduced q11EdgeS001G004082E0AtanShifted q11EdgeS001G004082E0AtanPositive
    q11EdgeS001G004082E0AtanReduced_exact q11EdgeS001G004082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E0AtanMagnitude = N3.frac (751945278600549850361) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (1 : Int) * 24434537587500000000 < (751945278600549850361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727510741013049850360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082E0AtanShifted.lo = N3.frac (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e29112462332133e
  have hBridge24 : q11EdgeS001G004082E0AtanShifted.hi = N3.frac (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50df908146c89c72
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5022378422506632030910252038099993213485813850348445842801643089553113396624150046460062048292309269019602706136077250193447340112084125598770843791484797811849 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082E0AtanShifted.hi) = N3.frac (4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5022378422366012866389838860743600369392565661399446058180378946473721922169008182968043105777613115315494775910904277280718061456970930507972166857232410510199 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082E0AtanShifted.lo) = N3.frac (4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082E0AtanPositive.lo = N3.frac (4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2a93313797940df
  have hBridge46 : q11EdgeS001G004082E0AtanPositive.hi = N3.frac (4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52c4975d4ff9efd0
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082E0AtanShifted.hi) = q11EdgeS001G004082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082E0AtanShifted.lo) = q11EdgeS001G004082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082E0AtanValue_exact : atanI q11EdgeS001G004082E0AtanArgument = q11EdgeS001G004082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082E0AtanArgument q11EdgeS001G004082E0AtanMagnitude q11EdgeS001G004082E0AtanPositive q11EdgeS001G004082E0AtanValue
    q11EdgeS001G004082E0AtanMagnitude_exact q11EdgeS001G004082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E0AtanArgument = N3.frac (751945278600549850361) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (0 : Int) * 24434537587500000000 ≤ (751945278600549850361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751945278600549850361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082E0AtanPositive.lo = N3.frac (4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2a93313797940df
  have hBridge10 : q11EdgeS001G004082E0AtanPositive.hi = N3.frac (4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52c4975d4ff9efd0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691392652797 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 913106236720209151432186540843862372153112819015393310587917212952530700385651634382567561231666356172776510517831486353980250967486908690745485382635894720112748749737951232 rfl
  have hInt13 : (4536480329515749135160886830925481554226809607938125465027537332919646237450401824081366612508034925951105760361464897404662280238856435606712753377361233499338902128802249307 : Int) * 1099511627776 < ((1691392652797 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2035891361933425059262696057028121704078860000264803758257579980565276236795319672111770464944740699004457303212687381618223575454701241910998185122632943679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G004082E0AtanPositive.lo) = N3.frac (1691392652797) 1099511627776 := root129_rdn_cert (1691392652797 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691392652799 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 913106275401996047946306085826371121726072189538570179127526692842103237728843326921803905865727858315343294511527933842011795321878334946793698580977149625878453218101428223 rfl
  have hInt17 : (4536480329518431232887584279729532975022663174922026549513564448280226289919094143565878005564047359878141276676146160832112652162716724860262406941964475951063784116582499749 : Int) * 1099511627776 ≤ (1691392652799 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2035891323251638162748576512045612954505900629741626889717970500675703699452127979572534120310679196861890519218990934130192031100309815654949971924291688774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G004082E0AtanPositive.hi) = N3.frac (1691392652799) 1099511627776 := root129_rup_cert (1691392652799 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082E0AtanValue.lo = N3.frac (1691392652797) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G004082E0AtanValue.hi = N3.frac (1691392652799) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691392652797 : Int) * 1099511627776 = (1691392652797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082E0AtanPositive.lo) = q11EdgeS001G004082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691392652799 : Int) * 1099511627776 = (1691392652799 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082E0AtanPositive.hi) = q11EdgeS001G004082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082E0 : EV := ⟨⟨((-191827719855 : Rat) / 1099511627776), ((-95913859795 : Rat) / 549755813888)⟩, ⟨((1929470536631 : Rat) / 2199023255552), ((1929470536851 : Rat) / 2199023255552)⟩, ⟨((1691392652797 : Rat) / 1099511627776), ((1691392652799 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G004082E0AtU_exact : edge q11EdgeS001G004082E0U q11EdgeS001G004082Y = q11EdgeS001G004082E0 := by
  refine q11Edge082_exact q11EdgeS001G004082E0U q11EdgeS001G004082Y q11EdgeS001G004082E0LogArgument q11EdgeS001G004082E0AtanArgument q11EdgeS001G004082E0LogValue q11EdgeS001G004082E0AtanValue q11EdgeS001G004082E0
    q11EdgeS001G004082E0LogArgument_exact q11EdgeS001G004082E0AtanArgument_exact q11EdgeS001G004082E0LogValue_exact q11EdgeS001G004082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E0U = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (312864323564914445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312864323564914444999 rfl
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (751945278600549850361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751945278600549850361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082E0LogValue.lo = N3.frac (1929470536631) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082E0LogValue.hi = N3.frac (1929470536851) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929470536631 : Int) * (2199023255552 : Int) = (1929470536631 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.lo) = N3.frac (1929470536631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1929470536851 : Int) * (2199023255552 : Int) = (1929470536851 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.hi) = N3.frac (1929470536851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082E0AtanValue.lo = N3.frac (1691392652797) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G004082E0AtanValue.hi = N3.frac (1691392652799) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929470536631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269552718921 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.lo) - (1 : Rat)) = N3.frac (-269552718921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751945278600549850361 : Int) * (-269552718921 : Int) * (687995923351792473248251248640000 : Int) = (-202688894326587050050407243380481 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.lo) - (1 : Rat))) = N3.frac (-202688894326587050050407243380481) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (1691392652797 : Int) * (2149987260474351478900785152 : Int) = (258302483437435209420234375 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082E0AtanValue.lo) = N3.frac (258302483437435209420234375) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-202688894326587050050407243380481 : Int) * 2149987260474351478900785152 + (258302483437435209420234375 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (-120032099626607783035932243380481 : Int) * 687995923351792473248251248640000 * 2149987260474351478900785152 := rfl
  have hBridge57 : ((q11EdgeS001G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E0AtanValue.lo)) = N3.frac (-120032099626607783035932243380481) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1929470536851 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269552718701 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.hi) - (1 : Rat)) = N3.frac (-269552718701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751945278600549850361 : Int) * (-269552718701 : Int) * (687995923351792473248251248640000 : Int) = (-202688894161159088758286276301061 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.hi) - (1 : Rat))) = N3.frac (-202688894161159088758286276301061) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (1691392652799 : Int) * (2149987260474351478900785152 : Int) = (258302483437740641140078125 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082E0AtanValue.hi) = N3.frac (258302483437740641140078125) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-202688894161159088758286276301061 : Int) * 2149987260474351478900785152 + (258302483437740641140078125 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (-120032099461082083593461276301061 : Int) * 687995923351792473248251248640000 * 2149987260474351478900785152 := rfl
  have hBridge77 : ((q11EdgeS001G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E0AtanValue.hi)) = N3.frac (-120032099461082083593461276301061) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-191827719855 : Int) * 687995923351792473248251248640000 ≤ (-120032099626607783035932243380481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287173843414622375851804531359744 rfl
  have hInt80 : (-120032099626607783035932243380481 : Int) * 1099511627776 < ((-191827719855 : Int)+1) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400822079937170097396446717280255 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E0AtanValue.lo))) = N3.frac (-191827719855) 1099511627776 := root129_rdn_cert (-191827719855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-191827719590 : Int)-1) * 687995923351792473248251248640000 < (-120032099461082083593461276301061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653681311293598119427467760369663 rfl
  have hInt84 : (-120032099461082083593461276301061 : Int) * 1099511627776 ≤ (-191827719590 : Int) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34314612058194353820783488270336 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E0AtanValue.hi))) = N3.frac (-191827719590) 1099511627776 := root129_rup_cert (-191827719590 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082E0.g.lo = N3.frac (-191827719855) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-191827719855 : Int) * 1099511627776 = (-191827719855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E0AtanValue.lo))) = q11EdgeS001G004082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082E0.g.hi = N3.frac (-95913859795) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-191827719590 : Int) * 549755813888 = (-95913859795 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E0AtanValue.hi))) = q11EdgeS001G004082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082E0.l.lo = N3.frac (1929470536631) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929470536631 : Int) * 2199023255552 = (1929470536631 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.lo) = q11EdgeS001G004082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082E0.l.hi = N3.frac (1929470536851) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1929470536851 : Int) * 2199023255552 = (1929470536851 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E0LogValue.hi) = q11EdgeS001G004082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082E0.a.lo = N3.frac (1691392652797) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691392652797 : Int) * 1099511627776 = (1691392652797 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G004082E0AtanValue.lo = q11EdgeS001G004082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082E0.a.hi = N3.frac (1691392652799) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691392652799 : Int) * 1099511627776 = (1691392652799 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G004082E0AtanValue.hi = q11EdgeS001G004082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082E0_exact : edge (q11EdgeS001G004082X) q11EdgeS001G004082Y = q11EdgeS001G004082E0 := by
  rw [q11EdgeS001G004082E0U_exact]
  exact q11EdgeS001G004082E0AtU_exact

end Li2Lean.P0.Q11Data
end
