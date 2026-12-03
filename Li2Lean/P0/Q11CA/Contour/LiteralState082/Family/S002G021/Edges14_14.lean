/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082E0U : Rat := ((12027430075132704493921 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082E0LogArgument : Rat := ((145456848612891925472786290630856828725954241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082E0AtanArgument : Rat := ((12027430075132704493921 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082E0U_exact : q11EdgeS002G021082X = q11EdgeS002G021082E0U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082E0U = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027430075132704493921 : Int) * 5030425598317546645000 = (12027430075132704493921 : Int) * 5030425598317546645000 := rfl
  have hBridge6 : q11EdgeS002G021082X = q11EdgeS002G021082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G021082E0LogArgument_exact : q11EdgeS002G021082E0U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082E0LogArgument := by
  have hBridge1 : q11EdgeS002G021082E0U = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027430075132704493921 : Int) * (12027430075132704493921 : Int) * (25305181700208447147234873291750756025000000 : Int) = (144659074212206693667563790630856828725954241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082E0U * q11EdgeS002G021082E0U) = N3.frac (144659074212206693667563790630856828725954241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0U ^ 2) = (q11EdgeS002G021082E0U * q11EdgeS002G021082E0U) := pow_two q11EdgeS002G021082E0U
  have hBridge8 : (q11EdgeS002G021082E0U ^ 2) = N3.frac (144659074212206693667563790630856828725954241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144659074212206693667563790630856828725954241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (145456848612891925472786290630856828725954241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082E0U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (145456848612891925472786290630856828725954241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082E0LogArgument = N3.frac (145456848612891925472786290630856828725954241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145456848612891925472786290630856828725954241 : Int) * 25305181700208447147234873291750756025000000 = (145456848612891925472786290630856828725954241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082E0U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082E0AtanArgument_exact : q11EdgeS002G021082E0U / q11EdgeS002G021082Y = q11EdgeS002G021082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G021082E0U = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12027430075132704493921 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (12027430075132704493921 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082E0U / q11EdgeS002G021082Y) = N3.frac (12027430075132704493921) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082E0AtanArgument = N3.frac (12027430075132704493921) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12027430075132704493921 : Int) * 893182176650000000000 = (12027430075132704493921 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082E0U / q11EdgeS002G021082Y) = q11EdgeS002G021082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082E0LogK : Int := 3
def q11EdgeS002G021082E0LogDown : Rat := ((790013574513 : Rat) / 1099511627776)
def q11EdgeS002G021082E0LogUp : Rat := ((395006787257 : Rat) / 549755813888)
def q11EdgeS002G021082E0LogY : Rat := ((-309498053263 : Rat) / 1889525202289)
theorem q11EdgeS002G021082E0LogK_exact : logRed q11EdgeS002G021082E0LogArgument = q11EdgeS002G021082E0LogK := by
  have hBridge1 : q11EdgeS002G021082E0LogArgument = N3.frac (145456848612891925472786290630856828725954241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6783232374750668496254464310578141261640639 : Int) * 145456848612891925472786290630856828725954241 + (38990733847686534067021047891301152088212980 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082E0LogArgument.num = (145456848612891925472786290630856828725954241 : Int) ∧ q11EdgeS002G021082E0LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (-6783232374750668496254464310578141261640639) (38990733847686534067021047891301152088212980) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145456848612891925472786290630856828725954241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145456848612891925472786290630856828725954241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145456848612891925472786290630856828725954241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101220726800833788588939493167003024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145456848612891925472786290630856828725954241 : Int) * 1 * (101220726800833788588939493167003024100000000 : Int) = (145456848612891925472786290630856828725954241 : Int) * 25305181700208447147234873291750756025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082E0LogArgument / pow2z (2 : Int)) = N3.frac (145456848612891925472786290630856828725954241) (101220726800833788588939493167003024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101220726800833788588939493167003024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101220726800833788588939493167003024099999999 rfl
  have hInt41 : (4 : Int) * 101220726800833788588939493167003024100000000 < (145456848612891925472786290630856828725954241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31487638635340622062600899224558389777862722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G021082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G021082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145456848612891925472786290630856828725954241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G021082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G021082E0LogDown_exact : rdn (q11EdgeS002G021082E0LogArgument / pow2z q11EdgeS002G021082E0LogK) = q11EdgeS002G021082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G021082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E0LogArgument = N3.frac (145456848612891925472786290630856828725954241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202441453601667577177878986334006048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145456848612891925472786290630856828725954241 : Int) * 1 * (202441453601667577177878986334006048200000000 : Int) = (145456848612891925472786290630856828725954241 : Int) * 25305181700208447147234873291750756025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E0LogArgument / pow2z q11EdgeS002G021082E0LogK) = N3.frac (145456848612891925472786290630856828725954241) (202441453601667577177878986334006048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202441453601667577177878986334006048200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790013574513 : Int) * 202441453601667577177878986334006048200000000 ≤ (145456848612891925472786290630856828725954241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66967971477653976233213820635814214200598016 rfl
  have hInt18 : (145456848612891925472786290630856828725954241 : Int) * 1099511627776 < ((790013574513 : Int)+1) * 202441453601667577177878986334006048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135473482124013600944665165698191833999401983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082E0LogArgument / pow2z q11EdgeS002G021082E0LogK)) = N3.frac (790013574513) 1099511627776 := root129_rdn_cert (790013574513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082E0LogDown = N3.frac (790013574513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790013574513 : Int) * 1099511627776 = (790013574513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082E0LogArgument / pow2z q11EdgeS002G021082E0LogK)) = q11EdgeS002G021082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082E0LogUp_exact : rup (q11EdgeS002G021082E0LogArgument / pow2z q11EdgeS002G021082E0LogK) = q11EdgeS002G021082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G021082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E0LogArgument = N3.frac (145456848612891925472786290630856828725954241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202441453601667577177878986334006048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145456848612891925472786290630856828725954241 : Int) * 1 * (202441453601667577177878986334006048200000000 : Int) = (145456848612891925472786290630856828725954241 : Int) * 25305181700208447147234873291750756025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E0LogArgument / pow2z q11EdgeS002G021082E0LogK) = N3.frac (145456848612891925472786290630856828725954241) (202441453601667577177878986334006048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202441453601667577177878986334006048200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790013574514 : Int)-1) * 202441453601667577177878986334006048200000000 < (145456848612891925472786290630856828725954241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66967971477653976233213820635814214200598015 rfl
  have hInt18 : (145456848612891925472786290630856828725954241 : Int) * 1099511627776 ≤ (790013574514 : Int) * 202441453601667577177878986334006048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135473482124013600944665165698191833999401984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082E0LogArgument / pow2z q11EdgeS002G021082E0LogK)) = N3.frac (790013574514) 1099511627776 := root129_rup_cert (790013574514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082E0LogUp = N3.frac (395006787257) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790013574514 : Int) * 549755813888 = (395006787257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082E0LogArgument / pow2z q11EdgeS002G021082E0LogK)) = q11EdgeS002G021082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082E0LogY_exact : logCoordinate q11EdgeS002G021082E0LogDown = q11EdgeS002G021082E0LogY := by
  have hBridge1 : q11EdgeS002G021082E0LogDown = N3.frac (790013574513) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((790013574513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309498053263 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082E0LogDown - (1 : Rat)) = N3.frac (-309498053263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((790013574513 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889525202289 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082E0LogDown + (1 : Rat)) = N3.frac (1889525202289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-309498053263 : Int) * 1099511627776 * (1889525202289 : Int) = (-309498053263 : Int) * 1099511627776 * (1889525202289 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082E0LogDown - (1 : Rat)) / (q11EdgeS002G021082E0LogDown + (1 : Rat))) = N3.frac (-309498053263) (1889525202289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082E0LogDown = ((q11EdgeS002G021082E0LogDown - (1 : Rat)) / (q11EdgeS002G021082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082E0LogDown = N3.frac (-309498053263) (1889525202289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt23 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-309498053263 : Int) * 1889525202289 = (-309498053263 : Int) * 1889525202289 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082E0LogDown = q11EdgeS002G021082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082E0LogH0 : Rat := ((289775689979767630988807619934385586864057543141680564800257332410093804437864205718657654103188240652473012602861822139586484 : Rat) / 287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495)
def q11EdgeS002G021082E0LogH1 : Rat := ((27250566485994914101885218930288919055396266469609769873614531414617242658112462700373427371740195781 : Rat) / 80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095)
def q11EdgeS002G021082E0LogH2 : Rat := ((4593772097553391171110284464767075063618771405594623785539612050901147650464 : Rat) / 22527932289040780949749419103292752508386500760029746758825810936753751791695)
def q11EdgeS002G021082E0LogH3 : Rat := ((1288872810845668712462623682517874243934773340137775 : Rat) / 8833727335725463868975338300264948514487898508042613)
def q11EdgeS002G021082E0LogH4 : Rat := ((40135461795700431143759252 : Rat) / 353460243518443350713112579)
def q11EdgeS002G021082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082E0LogP1 : Rat := ((95789044973586784947169 : Rat) / 3570305490085286370839521)
def q11EdgeS002G021082E0LogP2 : Rat := ((9175541136951831710117045856637098126121114561 : Rat) / 12747081292533136896068309235591556297962335509441)
def q11EdgeS002G021082E0LogP3 : Rat := ((878916322624474629236422471419033112619022618700455598959571781627809 : Rat) / 45510974321294506969190745663217681835124243959656054058233961488391417761)
def q11EdgeS002G021082E0LogP4 : Rat := ((84190555155895312518362346869128444975541913195451386998866636269239654027703494108886222721 : Rat) / 162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481)
def q11EdgeS002G021082E0LogP5 : Rat := ((8064532874179294867360581544071752355125740595267603533301201847714667888800773114753788780015042936465773952426849 : Rat) / 580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601)
def q11EdgeS002G021082E0LogP6 : Rat := ((772493902175729573011548776595500719587869492600867974842868626296396403130471675506836305689910908981369714736766737145931561909802140481 : Rat) / 2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121)
theorem q11EdgeS002G021082E0LogH6_exact : hsum (q11EdgeS002G021082E0LogY ^ 2) 6 0 = q11EdgeS002G021082E0LogH6 := by
  have hBridge1 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt2 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge6 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge8 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082E0LogH5_exact : hsum (q11EdgeS002G021082E0LogY ^ 2) 5 1 = q11EdgeS002G021082E0LogH5 := by
  have hBridge1 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt2 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge6 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge8 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95789044973586784947169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3570305490085286370839521 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH6)) = q11EdgeS002G021082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 5 0 q11EdgeS002G021082E0LogH6 q11EdgeS002G021082E0LogH5 q11EdgeS002G021082E0LogH6_exact hBridge32
theorem q11EdgeS002G021082E0LogH4_exact : hsum (q11EdgeS002G021082E0LogY ^ 2) 4 2 = q11EdgeS002G021082E0LogH4 := by
  have hBridge1 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt2 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge6 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge8 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E0LogH4 = N3.frac (40135461795700431143759252) (353460243518443350713112579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39273360390938150079234731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95789044973586784947169 : Int) * (1 : Int) * (39273360390938150079234731 : Int) = (95789044973586784947169 : Int) * 3570305490085286370839521 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH5) = N3.frac (95789044973586784947169) (39273360390938150079234731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39273360390938150079234731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353460243518443350713112579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39273360390938150079234731 + (95789044973586784947169 : Int) * 9) * (353460243518443350713112579 : Int) = (40135461795700431143759252 : Int) * 9 * 39273360390938150079234731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH5)) = N3.frac (40135461795700431143759252) (353460243518443350713112579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353460243518443350713112579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353460243518443350713112579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40135461795700431143759252 : Int) * 353460243518443350713112579 = (40135461795700431143759252 : Int) * 353460243518443350713112579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH5)) = q11EdgeS002G021082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 4 1 q11EdgeS002G021082E0LogH5 q11EdgeS002G021082E0LogH4 q11EdgeS002G021082E0LogH5_exact hBridge32
theorem q11EdgeS002G021082E0LogH3_exact : hsum (q11EdgeS002G021082E0LogY ^ 2) 3 3 = q11EdgeS002G021082E0LogH3 := by
  have hBridge1 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt2 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge6 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge8 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E0LogH3 = N3.frac (1288872810845668712462623682517874243934773340137775) (8833727335725463868975338300264948514487898508042613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E0LogH4 = N3.frac (40135461795700431143759252) (353460243518443350713112579) := rfl
  have hInt19 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353460243518443350713112579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1261961047960780552710762614323564073498271215434659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95789044973586784947169 : Int) * (40135461795700431143759252 : Int) * (1261961047960780552710762614323564073498271215434659 : Int) = (3844537554984022821694438313472881490928874957588 : Int) * 3570305490085286370839521 * 353460243518443350713112579 := rfl
  have hBridge23 : ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH4) = N3.frac (3844537554984022821694438313472881490928874957588) (1261961047960780552710762614323564073498271215434659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1261961047960780552710762614323564073498271215434659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8833727335725463868975338300264948514487898508042613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1261961047960780552710762614323564073498271215434659 + (3844537554984022821694438313472881490928874957588 : Int) * 7) * (8833727335725463868975338300264948514487898508042613 : Int) = (1288872810845668712462623682517874243934773340137775 : Int) * 7 * 1261961047960780552710762614323564073498271215434659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH4)) = N3.frac (1288872810845668712462623682517874243934773340137775) (8833727335725463868975338300264948514487898508042613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8833727335725463868975338300264948514487898508042613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8833727335725463868975338300264948514487898508042613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1288872810845668712462623682517874243934773340137775 : Int) * 8833727335725463868975338300264948514487898508042613 = (1288872810845668712462623682517874243934773340137775 : Int) * 8833727335725463868975338300264948514487898508042613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH4)) = q11EdgeS002G021082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 3 2 q11EdgeS002G021082E0LogH4 q11EdgeS002G021082E0LogH3 q11EdgeS002G021082E0LogH4_exact hBridge32
theorem q11EdgeS002G021082E0LogH2_exact : hsum (q11EdgeS002G021082E0LogY ^ 2) 2 4 = q11EdgeS002G021082E0LogH2 := by
  have hBridge1 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt2 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge6 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge8 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E0LogH2 = N3.frac (4593772097553391171110284464767075063618771405594623785539612050901147650464) (22527932289040780949749419103292752508386500760029746758825810936753751791695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E0LogH3 = N3.frac (1288872810845668712462623682517874243934773340137775) (8833727335725463868975338300264948514487898508042613) := rfl
  have hInt19 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8833727335725463868975338300264948514487898508042613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4505586457808156189949883820658550501677300152005949351765162187350750358339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95789044973586784947169 : Int) * (1288872810845668712462623682517874243934773340137775 : Int) * (4505586457808156189949883820658550501677300152005949351765162187350750358339 : Int) = (17637127949046996232080128821704912388294250717734886754889972710079458425 : Int) * 3570305490085286370839521 * 8833727335725463868975338300264948514487898508042613 := rfl
  have hBridge23 : ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH3) = N3.frac (17637127949046996232080128821704912388294250717734886754889972710079458425) (4505586457808156189949883820658550501677300152005949351765162187350750358339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4505586457808156189949883820658550501677300152005949351765162187350750358339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22527932289040780949749419103292752508386500760029746758825810936753751791695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4505586457808156189949883820658550501677300152005949351765162187350750358339 + (17637127949046996232080128821704912388294250717734886754889972710079458425 : Int) * 5) * (22527932289040780949749419103292752508386500760029746758825810936753751791695 : Int) = (4593772097553391171110284464767075063618771405594623785539612050901147650464 : Int) * 5 * 4505586457808156189949883820658550501677300152005949351765162187350750358339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH3)) = N3.frac (4593772097553391171110284464767075063618771405594623785539612050901147650464) (22527932289040780949749419103292752508386500760029746758825810936753751791695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22527932289040780949749419103292752508386500760029746758825810936753751791695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22527932289040780949749419103292752508386500760029746758825810936753751791695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4593772097553391171110284464767075063618771405594623785539612050901147650464 : Int) * 22527932289040780949749419103292752508386500760029746758825810936753751791695 = (4593772097553391171110284464767075063618771405594623785539612050901147650464 : Int) * 22527932289040780949749419103292752508386500760029746758825810936753751791695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH3)) = q11EdgeS002G021082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 2 3 q11EdgeS002G021082E0LogH3 q11EdgeS002G021082E0LogH2 q11EdgeS002G021082E0LogH3_exact hBridge32
theorem q11EdgeS002G021082E0LogH1_exact : hsum (q11EdgeS002G021082E0LogY ^ 2) 1 5 = q11EdgeS002G021082E0LogH1 := by
  have hBridge1 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt2 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge6 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge8 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E0LogH1 = N3.frac (27250566485994914101885218930288919055396266469609769873614531414617242658112462700373427371740195781) (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E0LogH2 = N3.frac (4593772097553391171110284464767075063618771405594623785539612050901147650464) (22527932289040780949749419103292752508386500760029746758825810936753751791695) := rfl
  have hInt19 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22527932289040780949749419103292752508386500760029746758825810936753751791695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95789044973586784947169 : Int) * (4593772097553391171110284464767075063618771405594623785539612050901147650464 : Int) * (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 : Int) = (440033042050949886475713469890893326547376239880606039693257935005771089511054165980390986718336416 : Int) * 3570305490085286370839521 * 22527932289040780949749419103292752508386500760029746758825810936753751791695 := rfl
  have hBridge23 : ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH2) = N3.frac (440033042050949886475713469890893326547376239880606039693257935005771089511054165980390986718336416) (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 + (440033042050949886475713469890893326547376239880606039693257935005771089511054165980390986718336416 : Int) * 3) * (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 : Int) = (27250566485994914101885218930288919055396266469609769873614531414617242658112462700373427371740195781 : Int) * 3 * 80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH2)) = N3.frac (27250566485994914101885218930288919055396266469609769873614531414617242658112462700373427371740195781) (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27250566485994914101885218930288919055396266469609769873614531414617242658112462700373427371740195781 : Int) * 80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 = (27250566485994914101885218930288919055396266469609769873614531414617242658112462700373427371740195781 : Int) * 80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH2)) = q11EdgeS002G021082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 1 4 q11EdgeS002G021082E0LogH2 q11EdgeS002G021082E0LogH1 q11EdgeS002G021082E0LogH2_exact hBridge32
theorem q11EdgeS002G021082E0LogH0_exact : hsum (q11EdgeS002G021082E0LogY ^ 2) 0 6 = q11EdgeS002G021082E0LogH0 := by
  have hBridge1 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt2 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge6 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge8 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E0LogH0 = N3.frac (289775689979767630988807619934385586864057543141680564800257332410093804437864205718657654103188240652473012602861822139586484) (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E0LogH1 = N3.frac (27250566485994914101885218930288919055396266469609769873614531414617242658112462700373427371740195781) (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095) := rfl
  have hInt19 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95789044973586784947169 : Int) * (27250566485994914101885218930288919055396266469609769873614531414617242658112462700373427371740195781 : Int) * (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 : Int) = (2610305738682683623770564987847073630554221229255568999788572690700427517182385622465352232960669907594931888217947801693989 : Int) * 3570305490085286370839521 * 80431600331831892646228516381194077186546670689187491501763820438834414705804225603179109155065578095 := rfl
  have hBridge23 : ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH1) = N3.frac (2610305738682683623770564987847073630554221229255568999788572690700427517182385622465352232960669907594931888217947801693989) (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 + (2610305738682683623770564987847073630554221229255568999788572690700427517182385622465352232960669907594931888217947801693989 : Int) * 1) * (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 : Int) = (289775689979767630988807619934385586864057543141680564800257332410093804437864205718657654103188240652473012602861822139586484 : Int) * 1 * 287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH1)) = N3.frac (289775689979767630988807619934385586864057543141680564800257332410093804437864205718657654103188240652473012602861822139586484) (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289775689979767630988807619934385586864057543141680564800257332410093804437864205718657654103188240652473012602861822139586484 : Int) * 287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 = (289775689979767630988807619934385586864057543141680564800257332410093804437864205718657654103188240652473012602861822139586484 : Int) * 287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082E0LogY ^ 2) * q11EdgeS002G021082E0LogH1)) = q11EdgeS002G021082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 0 5 q11EdgeS002G021082E0LogH1 q11EdgeS002G021082E0LogH0 q11EdgeS002G021082E0LogH1_exact hBridge32
theorem q11EdgeS002G021082E0LogP0_exact : (q11EdgeS002G021082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082E0LogP0 := by
  have hBridge1 : q11EdgeS002G021082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082E0LogP1_exact : (q11EdgeS002G021082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082E0LogP1 := by
  have hBridge1 : q11EdgeS002G021082E0LogP1 = N3.frac (95789044973586784947169) (3570305490085286370839521) := rfl
  have hBridge2 : q11EdgeS002G021082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt4 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge8 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge10 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95789044973586784947169 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1 * 3570305490085286370839521 := rfl
  have hBridge15 : (q11EdgeS002G021082E0LogP0 * (q11EdgeS002G021082E0LogY ^ 2)) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95789044973586784947169 : Int) * 3570305490085286370839521 = (95789044973586784947169 : Int) * 3570305490085286370839521 := rfl
  have hBridge19 : (q11EdgeS002G021082E0LogP0 * (q11EdgeS002G021082E0LogY ^ 2)) = q11EdgeS002G021082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 0 q11EdgeS002G021082E0LogP0 q11EdgeS002G021082E0LogP1 q11EdgeS002G021082E0LogP0_exact hBridge19
theorem q11EdgeS002G021082E0LogP2_exact : (q11EdgeS002G021082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082E0LogP2 := by
  have hBridge1 : q11EdgeS002G021082E0LogP2 = N3.frac (9175541136951831710117045856637098126121114561) (12747081292533136896068309235591556297962335509441) := rfl
  have hBridge2 : q11EdgeS002G021082E0LogP1 = N3.frac (95789044973586784947169) (3570305490085286370839521) := rfl
  have hBridge3 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt4 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge8 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge10 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge9.trans hBridge8
  have hInt11 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12747081292533136896068309235591556297962335509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95789044973586784947169 : Int) * (95789044973586784947169 : Int) * (12747081292533136896068309235591556297962335509441 : Int) = (9175541136951831710117045856637098126121114561 : Int) * 3570305490085286370839521 * 3570305490085286370839521 := rfl
  have hBridge15 : (q11EdgeS002G021082E0LogP1 * (q11EdgeS002G021082E0LogY ^ 2)) = N3.frac (9175541136951831710117045856637098126121114561) (12747081292533136896068309235591556297962335509441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12747081292533136896068309235591556297962335509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12747081292533136896068309235591556297962335509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9175541136951831710117045856637098126121114561 : Int) * 12747081292533136896068309235591556297962335509441 = (9175541136951831710117045856637098126121114561 : Int) * 12747081292533136896068309235591556297962335509441 := rfl
  have hBridge19 : (q11EdgeS002G021082E0LogP1 * (q11EdgeS002G021082E0LogY ^ 2)) = q11EdgeS002G021082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 1 q11EdgeS002G021082E0LogP1 q11EdgeS002G021082E0LogP2 q11EdgeS002G021082E0LogP1_exact hBridge19
theorem q11EdgeS002G021082E0LogP3_exact : (q11EdgeS002G021082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082E0LogP3 := by
  have hBridge1 : q11EdgeS002G021082E0LogP3 = N3.frac (878916322624474629236422471419033112619022618700455598959571781627809) (45510974321294506969190745663217681835124243959656054058233961488391417761) := rfl
  have hBridge2 : q11EdgeS002G021082E0LogP2 = N3.frac (9175541136951831710117045856637098126121114561) (12747081292533136896068309235591556297962335509441) := rfl
  have hBridge3 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt4 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge8 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge10 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge9.trans hBridge8
  have hInt11 : (12747081292533136896068309235591556297962335509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45510974321294506969190745663217681835124243959656054058233961488391417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9175541136951831710117045856637098126121114561 : Int) * (95789044973586784947169 : Int) * (45510974321294506969190745663217681835124243959656054058233961488391417761 : Int) = (878916322624474629236422471419033112619022618700455598959571781627809 : Int) * 12747081292533136896068309235591556297962335509441 * 3570305490085286370839521 := rfl
  have hBridge15 : (q11EdgeS002G021082E0LogP2 * (q11EdgeS002G021082E0LogY ^ 2)) = N3.frac (878916322624474629236422471419033112619022618700455598959571781627809) (45510974321294506969190745663217681835124243959656054058233961488391417761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45510974321294506969190745663217681835124243959656054058233961488391417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45510974321294506969190745663217681835124243959656054058233961488391417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (878916322624474629236422471419033112619022618700455598959571781627809 : Int) * 45510974321294506969190745663217681835124243959656054058233961488391417761 = (878916322624474629236422471419033112619022618700455598959571781627809 : Int) * 45510974321294506969190745663217681835124243959656054058233961488391417761 := rfl
  have hBridge19 : (q11EdgeS002G021082E0LogP2 * (q11EdgeS002G021082E0LogY ^ 2)) = q11EdgeS002G021082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 2 q11EdgeS002G021082E0LogP2 q11EdgeS002G021082E0LogP3 q11EdgeS002G021082E0LogP2_exact hBridge19
theorem q11EdgeS002G021082E0LogP4_exact : (q11EdgeS002G021082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082E0LogP4 := by
  have hBridge1 : q11EdgeS002G021082E0LogP4 = N3.frac (84190555155895312518362346869128444975541913195451386998866636269239654027703494108886222721) (162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481) := rfl
  have hBridge2 : q11EdgeS002G021082E0LogP3 = N3.frac (878916322624474629236422471419033112619022618700455598959571781627809) (45510974321294506969190745663217681835124243959656054058233961488391417761) := rfl
  have hBridge3 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt4 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge8 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge10 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge9.trans hBridge8
  have hInt11 : (45510974321294506969190745663217681835124243959656054058233961488391417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (878916322624474629236422471419033112619022618700455598959571781627809 : Int) * (95789044973586784947169 : Int) * (162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481 : Int) = (84190555155895312518362346869128444975541913195451386998866636269239654027703494108886222721 : Int) * 45510974321294506969190745663217681835124243959656054058233961488391417761 * 3570305490085286370839521 := rfl
  have hBridge15 : (q11EdgeS002G021082E0LogP3 * (q11EdgeS002G021082E0LogY ^ 2)) = N3.frac (84190555155895312518362346869128444975541913195451386998866636269239654027703494108886222721) (162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84190555155895312518362346869128444975541913195451386998866636269239654027703494108886222721 : Int) * 162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481 = (84190555155895312518362346869128444975541913195451386998866636269239654027703494108886222721 : Int) * 162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481 := rfl
  have hBridge19 : (q11EdgeS002G021082E0LogP3 * (q11EdgeS002G021082E0LogY ^ 2)) = q11EdgeS002G021082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 3 q11EdgeS002G021082E0LogP3 q11EdgeS002G021082E0LogP4 q11EdgeS002G021082E0LogP3_exact hBridge19
theorem q11EdgeS002G021082E0LogP5_exact : (q11EdgeS002G021082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082E0LogP5 := by
  have hBridge1 : q11EdgeS002G021082E0LogP5 = N3.frac (8064532874179294867360581544071752355125740595267603533301201847714667888800773114753788780015042936465773952426849) (580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601) := rfl
  have hBridge2 : q11EdgeS002G021082E0LogP4 = N3.frac (84190555155895312518362346869128444975541913195451386998866636269239654027703494108886222721) (162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481) := rfl
  have hBridge3 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt4 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge8 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge10 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge9.trans hBridge8
  have hInt11 : (162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84190555155895312518362346869128444975541913195451386998866636269239654027703494108886222721 : Int) * (95789044973586784947169 : Int) * (580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601 : Int) = (8064532874179294867360581544071752355125740595267603533301201847714667888800773114753788780015042936465773952426849 : Int) * 162488081478448267972178820972109246841508425634722205054068324118857403446069142632685069000132481 * 3570305490085286370839521 := rfl
  have hBridge15 : (q11EdgeS002G021082E0LogP4 * (q11EdgeS002G021082E0LogY ^ 2)) = N3.frac (8064532874179294867360581544071752355125740595267603533301201847714667888800773114753788780015042936465773952426849) (580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8064532874179294867360581544071752355125740595267603533301201847714667888800773114753788780015042936465773952426849 : Int) * 580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601 = (8064532874179294867360581544071752355125740595267603533301201847714667888800773114753788780015042936465773952426849 : Int) * 580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601 := rfl
  have hBridge19 : (q11EdgeS002G021082E0LogP4 * (q11EdgeS002G021082E0LogY ^ 2)) = q11EdgeS002G021082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 4 q11EdgeS002G021082E0LogP4 q11EdgeS002G021082E0LogP5 q11EdgeS002G021082E0LogP4_exact hBridge19
theorem q11EdgeS002G021082E0LogP6_exact : (q11EdgeS002G021082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082E0LogP6 := by
  have hBridge1 : q11EdgeS002G021082E0LogP6 = N3.frac (772493902175729573011548776595500719587869492600867974842868626296396403130471675506836305689910908981369714736766737145931561909802140481) (2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121) := rfl
  have hBridge2 : q11EdgeS002G021082E0LogP5 = N3.frac (8064532874179294867360581544071752355125740595267603533301201847714667888800773114753788780015042936465773952426849) (580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601) := rfl
  have hBridge3 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hInt4 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge8 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge10 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge9.trans hBridge8
  have hInt11 : (580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8064532874179294867360581544071752355125740595267603533301201847714667888800773114753788780015042936465773952426849 : Int) * (95789044973586784947169 : Int) * (2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121 : Int) = (772493902175729573011548776595500719587869492600867974842868626296396403130471675506836305689910908981369714736766737145931561909802140481 : Int) * 580132089375929186596034454437451541885865296792777769293876282261400761455922868881196569434803173221975920635644190581601 * 3570305490085286370839521 := rfl
  have hBridge15 : (q11EdgeS002G021082E0LogP5 * (q11EdgeS002G021082E0LogY ^ 2)) = N3.frac (772493902175729573011548776595500719587869492600867974842868626296396403130471675506836305689910908981369714736766737145931561909802140481) (2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (772493902175729573011548776595500719587869492600867974842868626296396403130471675506836305689910908981369714736766737145931561909802140481 : Int) * 2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121 = (772493902175729573011548776595500719587869492600867974842868626296396403130471675506836305689910908981369714736766737145931561909802140481 : Int) * 2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121 := rfl
  have hBridge19 : (q11EdgeS002G021082E0LogP5 * (q11EdgeS002G021082E0LogY ^ 2)) = q11EdgeS002G021082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0LogY ^ 2) 5 q11EdgeS002G021082E0LogP5 q11EdgeS002G021082E0LogP6 q11EdgeS002G021082E0LogP5_exact hBridge19
def q11EdgeS002G021082E0LogPositive : QI := ⟨((961451606559 : Rat) / 549755813888), ((1922903213397 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082E0LogPositive_exact : logPos q11EdgeS002G021082E0LogArgument q11EdgeS002G021082E0LogK = q11EdgeS002G021082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082E0LogArgument q11EdgeS002G021082E0LogK q11EdgeS002G021082E0LogDown q11EdgeS002G021082E0LogUp q11EdgeS002G021082E0LogY q11EdgeS002G021082E0LogH0 q11EdgeS002G021082E0LogP6 q11EdgeS002G021082E0LogPositive
    q11EdgeS002G021082E0LogDown_exact q11EdgeS002G021082E0LogUp_exact q11EdgeS002G021082E0LogY_exact q11EdgeS002G021082E0LogH0_exact q11EdgeS002G021082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E0LogDown = N3.frac (790013574513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082E0LogUp = N3.frac (395006787257) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G021082E0LogY = N3.frac (-309498053263) (1889525202289) := rfl
  have hBridge7 : q11EdgeS002G021082E0LogH0 = N3.frac (289775689979767630988807619934385586864057543141680564800257332410093804437864205718657654103188240652473012602861822139586484) (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495) := rfl
  have hBridge8 : q11EdgeS002G021082E0LogP6 = N3.frac (772493902175729573011548776595500719587869492600867974842868626296396403130471675506836305689910908981369714736766737145931561909802140481) (2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (790013574513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790013574512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889525202289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1889525202288 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-309498053263 : Int) * 1 < (0 : Int) * 1889525202289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309498053262 rfl
  have hBridge16 : q11EdgeS002G021082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082E0LogY) = N3.frac (309498053263) (1889525202289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309498053263) (1889525202289))
  have hInt18 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-309498053263 : Int) * (289775689979767630988807619934385586864057543141680564800257332410093804437864205718657654103188240652473012602861822139586484 : Int) * (542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 : Int) = (-89685011931680697648137310111312730928431594627560771799881966822365508444736401715474295822491184603574354327230598494786970245826897292 : Int) * 1889525202289 * 287165384241084947365037054946538513233503321912424995800468759719393376920681820096192301870227570744878080714643874337892495 := rfl
  have hBridge22 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0) = N3.frac (-89685011931680697648137310111312730928431594627560771799881966822365508444736401715474295822491184603574354327230598494786970245826897292) (542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-89685011931680697648137310111312730928431594627560771799881966822365508444736401715474295822491184603574354327230598494786970245826897292 : Int) * (542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 : Int) = (-179370023863361395296274620222625461856863189255121543599763933644731016889472803430948591644982369207148708654461196989573940491653794584 : Int) * 1 * 542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) = N3.frac (-179370023863361395296274620222625461856863189255121543599763933644731016889472803430948591644982369207148708654461196989573940491653794584) (542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3913676776961568212241659524282038174916664604807777868405006027699580044121862639847131919550310473672180451998012056360030845305622084907505625002252642593969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309498053263 : Int) * (772493902175729573011548776595500719587869492600867974842868626296396403130471675506836305689910908981369714736766737145931561909802140481 : Int) * (3913676776961568212241659524282038174916664604807777868405006027699580044121862639847131919550310473672180451998012056360030845305622084907505625002252642593969 : Int) = (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503 : Int) * 1889525202289 * 2071248783673528009265477862413985983278259897821866023427872091927210510714796384203271274767345005893399957570303668605004975783739584599626253121 := rfl
  have hBridge32 : ((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) = N3.frac (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503) (3913676776961568212241659524282038174916664604807777868405006027699580044121862639847131919550310473672180451998012056360030845305622084907505625002252642593969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1889525202289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-309498053263 : Int) * (-309498053263 : Int) * (3570305490085286370839521 : Int) = (95789044973586784947169 : Int) * 1889525202289 * 1889525202289 := rfl
  have hBridge37 : (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) = N3.frac (95789044973586784947169) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082E0LogY ^ 2) = (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogY) := pow_two q11EdgeS002G021082E0LogY
  have hBridge39 : (q11EdgeS002G021082E0LogY ^ 2) = N3.frac (95789044973586784947169) (3570305490085286370839521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3570305490085286370839521 - (95789044973586784947169 : Int) * 1) * (3570305490085286370839521 : Int) = (3474516445111699585892352 : Int) * 1 * 3570305490085286370839521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2)) = N3.frac (3474516445111699585892352) (3570305490085286370839521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3913676776961568212241659524282038174916664604807777868405006027699580044121862639847131919550310473672180451998012056360030845305622084907505625002252642593969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3570305490085286370839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3808675296880518162032387808100244496522590123399639325680487909533378659026492355041930231688178285053563145039834071233528706396090904399269318372224850198528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3474516445111699585892352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503 : Int) * 3570305490085286370839521 * (3808675296880518162032387808100244496522590123399639325680487909533378659026492355041930231688178285053563145039834071233528706396090904399269318372224850198528 : Int) = (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503 : Int) * 3913676776961568212241659524282038174916664604807777868405006027699580044121862639847131919550310473672180451998012056360030845305622084907505625002252642593969 * (3474516445111699585892352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))) = N3.frac (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503) (3808675296880518162032387808100244496522590123399639325680487909533378659026492355041930231688178285053563145039834071233528706396090904399269318372224850198528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3808675296880518162032387808100244496522590123399639325680487909533378659026492355041930231688178285053563145039834071233528706396090904399269318372224850198528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1904337648440259081016193904050122248261295061699819662840243954766689329513246177520965115844089142526781572519917035616764353198045452199634659186112425099264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503 : Int) * (1904337648440259081016193904050122248261295061699819662840243954766689329513246177520965115844089142526781572519917035616764353198045452199634659186112425099264 : Int) = (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503 : Int) * 1 * 3808675296880518162032387808100244496522590123399639325680487909533378659026492355041930231688178285053563145039834071233528706396090904399269318372224850198528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2)))) = N3.frac (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503) (1904337648440259081016193904050122248261295061699819662840243954766689329513246177520965115844089142526781572519917035616764353198045452199634659186112425099264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G021082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G021082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G021082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G021082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((395006787257 : Int) * 1099511627776 - (790013574513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G021082E0LogUp - q11EdgeS002G021082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790013574513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (790013574513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (790013574513 : Int) = (1 : Int) * 1099511627776 * (790013574513 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082E0LogUp - q11EdgeS002G021082E0LogDown) / q11EdgeS002G021082E0LogDown) = N3.frac (1) (790013574513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1904337648440259081016193904050122248261295061699819662840243954766689329513246177520965115844089142526781572519917035616764353198045452199634659186112425099264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-179370023863361395296274620222625461856863189255121543599763933644731016889472803430948591644982369207148708654461196989573940491653794584 : Int) * 1904337648440259081016193904050122248261295061699819662840243954766689329513246177520965115844089142526781572519917035616764353198045452199634659186112425099264 - (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503 : Int) * 542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055) * (104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520 : Int) = (-34623560995001203534122665313213848228047806144933443029167381135473087228893796648724133230785756176668913883873452801512107583916065319151568959551802306651641 : Int) * 542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 * 1904337648440259081016193904050122248261295061699819662840243954766689329513246177520965115844089142526781572519917035616764353198045452199634659186112425099264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))))) = N3.frac (-34623560995001203534122665313213848228047806144933443029167381135473087228893796648724133230785756176668913883873452801512107583916065319151568959551802306651641) (104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9988648477956223435963694069171593060910342063282974382039396048752585708926061607709224831717005046746538781032127090351299231137514102075567842029207552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34623560995001203534122665313213848228047806144933443029167381135473087228893796648724133230785756176668913883873452801512107583916065319151568959551802306651641 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520) * (9988648477956223435963694069171593060910342063282974382039396048752585708926061607709224831717005046746538781032127090351299231137514102075567842029207552000000000000000000000 : Int) = (17468850503953448516824920842340129156844118995753238608454897767377109030987965896424675461373023402543967525998526287355904740228300775751575017719134186455454312764880835927 : Int) * 104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))))) + ((q11EdgeS002G021082E0LogK : Rat) * L2.lo)) = N3.frac (17468850503953448516824920842340129156844118995753238608454897767377109030987965896424675461373023402543967525998526287355904740228300775751575017719134186455454312764880835927) (9988648477956223435963694069171593060910342063282974382039396048752585708926061607709224831717005046746538781032127090351299231137514102075567842029207552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1904337648440259081016193904050122248261295061699819662840243954766689329513246177520965115844089142526781572519917035616764353198045452199634659186112425099264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-179370023863361395296274620222625461856863189255121543599763933644731016889472803430948591644982369207148708654461196989573940491653794584 : Int) * 1904337648440259081016193904050122248261295061699819662840243954766689329513246177520965115844089142526781572519917035616764353198045452199634659186112425099264 + (239085358880926662973812570572876769517161259629676220877949098157193736401036342564327675459038196469640709046294947637598247151712724876379946439503 : Int) * 542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055) * (104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520 : Int) = (-34623560968701814057220732386094465465031361498045704469902996838898686431602485644610135548709711876174712272212974806419663343780258132463169223150008198306311 : Int) * 542606230748534447914754558773838992297864667828728326532420708689811705402418140025062464629986303638180813872979536342901012552809921055 * 1904337648440259081016193904050122248261295061699819662840243954766689329513246177520965115844089142526781572519917035616764353198045452199634659186112425099264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))))) = N3.frac (-34623560968701814057220732386094465465031361498045704469902996838898686431602485644610135548709711876174712272212974806419663343780258132463169223150008198306311) (104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790013574513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (34912856888071416485296888240918907884790409464496693818737805837389304374409513254551027123808300946324328829531812319640679808630833290326635418412061126819840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34623560968701814057220732386094465465031361498045704469902996838898686431602485644610135548709711876174712272212974806419663343780258132463169223150008198306311 : Int) * 790013574513 + (1 : Int) * 104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520) * (34912856888071416485296888240918907884790409464496693818737805837389304374409513254551027123808300946324328829531812319640679808630833290326635418412061126819840 : Int) = (-11541186989523078622035672204716439505098976768010348548665938011345359007345333261057159898290974571471467448792932226021006876600269685457057989534306058307757 : Int) * 104738570664214249455890664722756723654371228393490081456213417512167913123228539763653081371424902838972986488595436958922039425892499870979906255236183380459520 * 790013574513 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))))) + ((q11EdgeS002G021082E0LogUp - q11EdgeS002G021082E0LogDown) / q11EdgeS002G021082E0LogDown)) = N3.frac (-11541186989523078622035672204716439505098976768010348548665938011345359007345333261057159898290974571471467448792932226021006876600269685457057989534306058307757) (34912856888071416485296888240918907884790409464496693818737805837389304374409513254551027123808300946324328829531812319640679808630833290326635418412061126819840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (34912856888071416485296888240918907884790409464496693818737805837389304374409513254551027123808300946324328829531812319640679808630833290326635418412061126819840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3329549492652074478654564689723864353636780687760991460679798682917528569642020535903074943905668348915512927010709030117099743712504700691855947343069184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11541186989523078622035672204716439505098976768010348548665938011345359007345333261057159898290974571471467448792932226021006876600269685457057989534306058307757 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 34912856888071416485296888240918907884790409464496693818737805837389304374409513254551027123808300946324328829531812319640679808630833290326635418412061126819840) * (3329549492652074478654564689723864353636780687760991460679798682917528569642020535903074943905668348915512927010709030117099743712504700691855947343069184000000000000000000000 : Int) = (5822950168824732462187193119774933025639481132379536527796577123002041983413658472575606099482514443556623576705399762308472239255185118230247382069433533932636716632308496611 : Int) * 34912856888071416485296888240918907884790409464496693818737805837389304374409513254551027123808300946324328829531812319640679808630833290326635418412061126819840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))))) + ((q11EdgeS002G021082E0LogUp - q11EdgeS002G021082E0LogDown) / q11EdgeS002G021082E0LogDown)) + ((q11EdgeS002G021082E0LogK : Rat) * L2.hi)) = N3.frac (5822950168824732462187193119774933025639481132379536527796577123002041983413658472575606099482514443556623576705399762308472239255185118230247382069433533932636716632308496611) (3329549492652074478654564689723864353636780687760991460679798682917528569642020535903074943905668348915512927010709030117099743712504700691855947343069184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9988648477956223435963694069171593060910342063282974382039396048752585708926061607709224831717005046746538781032127090351299231137514102075567842029207552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1922903213118 : Int) * 9988648477956223435963694069171593060910342063282974382039396048752585708926061607709224831717005046746538781032127090351299231137514102075567842029207552000000000000000000000 ≤ (17468850503953448516824920842340129156844118995753238608454897767377109030987965896424675461373023402543967525998526287355904740228300775751575017719134186455454312764880835927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9211863303460196160928024972506248509984682718338628681972905197996649691780666749074931996918619728051023565171161033404594820991761245784625186894996005713543076763351908352 rfl
  have hInt115 : (17468850503953448516824920842340129156844118995753238608454897767377109030987965896424675461373023402543967525998526287355904740228300775751575017719134186455454312764880835927 : Int) * 1099511627776 < ((1922903213118 : Int)+1) * 9988648477956223435963694069171593060910342063282974382039396048752585708926061607709224831717005046746538781032127090351299231137514102075567842029207552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 776785174496027275035669096665344550925659344944345700066490850755936017145394858634292834798385318695515215860966056946704410145752856290942655134211546286456923236648091647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))))) + ((q11EdgeS002G021082E0LogK : Rat) * L2.lo))) = N3.frac (1922903213118) 1099511627776 := root129_rdn_cert (1922903213118 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3329549492652074478654564689723864353636780687760991460679798682917528569642020535903074943905668348915512927010709030117099743712504700691855947343069184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1922903213397 : Int)-1) * 3329549492652074478654564689723864353636780687760991460679798682917528569642020535903074943905668348915512927010709030117099743712504700691855947343069184000000000000000000000 < (5822950168824732462187193119774933025639481132379536527796577123002041983413658472575606099482514443556623576705399762308472239255185118230247382069433533932636716632308496611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320093136765223810629880267262539682538539749964913108613973935766358454693719238191532255684524587383289348066163866552979445425325865203958005769938172053567981355989467135 rfl
  have hInt119 : (5822950168824732462187193119774933025639481132379536527796577123002041983413658472575606099482514443556623576705399762308472239255185118230247382069433533932636716632308496611 : Int) * 1099511627776 ≤ (1922903213397 : Int) * 3329549492652074478654564689723864353636780687760991460679798682917528569642020535903074943905668348915512927010709030117099743712504700691855947343069184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2009456355886850668024684422461324671098240937796078352065824747151170114948301297711542688221143761532223578944545163564120298287178835487897941573131011946432018644010532864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))))) + ((q11EdgeS002G021082E0LogUp - q11EdgeS002G021082E0LogDown) / q11EdgeS002G021082E0LogDown)) + ((q11EdgeS002G021082E0LogK : Rat) * L2.hi))) = N3.frac (1922903213397) 1099511627776 := root129_rup_cert (1922903213397 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082E0LogPositive.lo = N3.frac (961451606559) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G021082E0LogPositive.hi = N3.frac (1922903213397) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1922903213118 : Int) * 549755813888 = (961451606559 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))))) + ((q11EdgeS002G021082E0LogK : Rat) * L2.lo))) = q11EdgeS002G021082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1922903213397 : Int) * 1099511627776 = (1922903213397 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082E0LogY * q11EdgeS002G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E0LogY) * q11EdgeS002G021082E0LogP6) / ((1 : Rat) - (q11EdgeS002G021082E0LogY ^ 2))))) + ((q11EdgeS002G021082E0LogUp - q11EdgeS002G021082E0LogDown) / q11EdgeS002G021082E0LogDown)) + ((q11EdgeS002G021082E0LogK : Rat) * L2.hi))) = q11EdgeS002G021082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082E0LogValue : QI := ⟨((961451606559 : Rat) / 549755813888), ((1922903213397 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082E0LogValue_exact : logI q11EdgeS002G021082E0LogArgument = q11EdgeS002G021082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082E0LogArgument q11EdgeS002G021082E0LogK q11EdgeS002G021082E0LogPositive q11EdgeS002G021082E0LogValue q11EdgeS002G021082E0LogK_exact q11EdgeS002G021082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E0LogArgument = N3.frac (145456848612891925472786290630856828725954241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (145456848612891925472786290630856828725954241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145456848612891925472786290630856828725954240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082E0LogPositive.lo = N3.frac (961451606559) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G021082E0LogPositive.hi = N3.frac (1922903213397) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G021082E0LogValue.lo = N3.frac (961451606559) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G021082E0LogValue.hi = N3.frac (1922903213397) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (961451606559 : Int) * 549755813888 = (961451606559 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G021082E0LogPositive.lo = q11EdgeS002G021082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1922903213397 : Int) * 1099511627776 = (1922903213397 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G021082E0LogPositive.hi = q11EdgeS002G021082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082E0AtanMagnitude : Rat := ((12027430075132704493921 : Rat) / 893182176650000000000)
def q11EdgeS002G021082E0AtanReduced : Rat := ((893182176650000000000 : Rat) / 12027430075132704493921)
def q11EdgeS002G021082E0AtanRatio : Rat := ((893182176650000000000 : Rat) / 12027430075132704493921)
def q11EdgeS002G021082E0AtanDown : Rat := ((20413009737 : Rat) / 274877906944)
def q11EdgeS002G021082E0AtanUp : Rat := ((81652038949 : Rat) / 1099511627776)
def q11EdgeS002G021082E0AtanIndex : Nat := 0
theorem q11EdgeS002G021082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082E0AtanArgument = q11EdgeS002G021082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082E0AtanArgument = N3.frac (12027430075132704493921) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (12027430075132704493921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027430075132704493921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082E0AtanMagnitude = N3.frac (12027430075132704493921) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027430075132704493921 : Int) * 893182176650000000000 = (12027430075132704493921 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082E0AtanArgument = q11EdgeS002G021082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082E0AtanMagnitude = q11EdgeS002G021082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G021082E0AtanMagnitude = N3.frac (12027430075132704493921) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (12027430075132704493921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11134247898482704493920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (12027430075132704493921 : Int) = (893182176650000000000 : Int) * 1 * (12027430075132704493921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082E0AtanMagnitude) = N3.frac (893182176650000000000) (12027430075132704493921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082E0AtanReduced = N3.frac (893182176650000000000) (12027430075132704493921) := rfl
  have hInt14 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 12027430075132704493921 = (893182176650000000000 : Int) * 12027430075132704493921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082E0AtanMagnitude) = q11EdgeS002G021082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082E0AtanIndex_exact : atIdx q11EdgeS002G021082E0AtanReduced = q11EdgeS002G021082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G021082E0AtanReduced = N3.frac (893182176650000000000) (12027430075132704493921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12027430075132704493921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12027430075132704493920 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (893182176650000000000 : Int) * 8 < (1 : Int) * 12027430075132704493921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4881972661932704493920 rfl
  have hBridge13 : q11EdgeS002G021082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082E0AtanIndex]
theorem q11EdgeS002G021082E0AtanRatio_exact : (q11EdgeS002G021082E0AtanReduced - (q11EdgeS002G021082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082E0AtanReduced * ((q11EdgeS002G021082E0AtanIndex : Rat) / 4)) = q11EdgeS002G021082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G021082E0AtanReduced = N3.frac (893182176650000000000) (12027430075132704493921) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 1 - (0 : Int) * 12027430075132704493921) * (12027430075132704493921 : Int) = (893182176650000000000 : Int) * 12027430075132704493921 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082E0AtanReduced - ((q11EdgeS002G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (893182176650000000000) (12027430075132704493921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12027430075132704493921 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082E0AtanReduced * ((q11EdgeS002G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082E0AtanReduced * ((q11EdgeS002G021082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (893182176650000000000 : Int) * 1 * (12027430075132704493921 : Int) = (893182176650000000000 : Int) * 12027430075132704493921 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082E0AtanReduced - ((q11EdgeS002G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082E0AtanReduced * ((q11EdgeS002G021082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (893182176650000000000) (12027430075132704493921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082E0AtanRatio = N3.frac (893182176650000000000) (12027430075132704493921) := rfl
  have hInt35 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12027430075132704493921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (893182176650000000000 : Int) * 12027430075132704493921 = (893182176650000000000 : Int) * 12027430075132704493921 := rfl
  have hBridge38 : ((q11EdgeS002G021082E0AtanReduced - ((q11EdgeS002G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082E0AtanReduced * ((q11EdgeS002G021082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082E0AtanDown_exact : rdn q11EdgeS002G021082E0AtanRatio = q11EdgeS002G021082E0AtanDown := by
  have hBridge1 : q11EdgeS002G021082E0AtanRatio = N3.frac (893182176650000000000) (12027430075132704493921) := rfl
  have hInt2 : 0 < (12027430075132704493921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81652038948 : Int) * 12027430075132704493921 ≤ (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9870125024187878764892 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 < ((81652038948 : Int)+1) * 12027430075132704493921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157305050944825729028 rfl
  have hBridge5 : (rdn q11EdgeS002G021082E0AtanRatio) = N3.frac (81652038948) 1099511627776 := root129_rdn_cert (81652038948 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81652038948 : Int) * 274877906944 = (20413009737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082E0AtanRatio) = q11EdgeS002G021082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082E0AtanUp_exact : rup q11EdgeS002G021082E0AtanRatio = q11EdgeS002G021082E0AtanUp := by
  have hBridge1 : q11EdgeS002G021082E0AtanRatio = N3.frac (893182176650000000000) (12027430075132704493921) := rfl
  have hInt2 : 0 < (12027430075132704493921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81652038949 : Int)-1) * 12027430075132704493921 < (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9870125024187878764891 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 ≤ (81652038949 : Int) * 12027430075132704493921 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2157305050944825729029 rfl
  have hBridge5 : (rup q11EdgeS002G021082E0AtanRatio) = N3.frac (81652038949) 1099511627776 := root129_rup_cert (81652038949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082E0AtanUp = N3.frac (81652038949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81652038949 : Int) * 1099511627776 = (81652038949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082E0AtanRatio) = q11EdgeS002G021082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082E0AtanH0 : Rat := ((946373619499934574118575458414322947201650153945408079235655069062191146752035395215099437366621486478496857858393517 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G021082E0AtanH1 : Rat := ((12506783734503830698065600534162552958513629818038282874356033602228339788208056942521387107241 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G021082E0AtanH2 : Rat := ((33084374303992327815597563031605342951977921528537187612356899942315917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G021082E0AtanH3 : Rat := ((62530748398220504506922236409631360682426582631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G021082E0AtanH4 : Rat := ((827386282286351846327975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G021082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082E0AtanP1 : Rat := ((416690966522856809169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G021082E0AtanP2 : Rat := ((173631361581752574057995777402388082470561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G021082E0AtanP3 : Rat := ((72350619876180107745516844116538098915433957813115946837373809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G021082E0AtanP4 : Rat := ((30147849724733303736322256948363236392391609371895630106784698556129000729431654721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G021082E0AtanP5 : Rat := ((12562336640384962936640100706194850086369755736781779065252824617900336759692711606407058980285794936849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G021082E0AtanP6 : Rat := ((5234612196467508069441257502461585239686459818883235793138430175178687536101407581056657119185589923303336422511523999168481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G021082E0AtanH6_exact : hsum (-q11EdgeS002G021082E0AtanDown ^ 2) 6 0 = q11EdgeS002G021082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge8 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (-416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082E0AtanH5_exact : hsum (-q11EdgeS002G021082E0AtanDown ^ 2) 5 1 = q11EdgeS002G021082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge8 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (-416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-416690966522856809169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH6)) = q11EdgeS002G021082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E0AtanDown ^ 2) 5 0 q11EdgeS002G021082E0AtanH6 q11EdgeS002G021082E0AtanH5 q11EdgeS002G021082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3cacd815774fd843 : q11EdgeS002G021082E0AtanH4 = N3.frac (827386282286351846327975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanH4_exact : hsum (-q11EdgeS002G021082E0AtanDown ^ 2) 4 2 = q11EdgeS002G021082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge8 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (-416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E0AtanH4 = N3.frac (827386282286351846327975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3cacd815774fd843
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-416690966522856809169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-416690966522856809169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH5) = N3.frac (-416690966522856809169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-416690966522856809169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827386282286351846327975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH5)) = N3.frac (827386282286351846327975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827386282286351846327975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827386282286351846327975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH5)) = q11EdgeS002G021082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E0AtanDown ^ 2) 4 1 q11EdgeS002G021082E0AtanH5 q11EdgeS002G021082E0AtanH4 q11EdgeS002G021082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_02ff84d7f98ed077 : q11EdgeS002G021082E0AtanH3 = N3.frac (62530748398220504506922236409631360682426582631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanH3_exact : hsum (-q11EdgeS002G021082E0AtanDown ^ 2) 3 3 = q11EdgeS002G021082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge8 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (-416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E0AtanH3 = N3.frac (62530748398220504506922236409631360682426582631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_02ff84d7f98ed077
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E0AtanH4 = N3.frac (827386282286351846327975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3cacd815774fd843
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-416690966522856809169 : Int) * (827386282286351846327975 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-38307154405961465663192320878060759773466975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH4) = N3.frac (-38307154405961465663192320878060759773466975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-38307154405961465663192320878060759773466975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62530748398220504506922236409631360682426582631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH4)) = N3.frac (62530748398220504506922236409631360682426582631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62530748398220504506922236409631360682426582631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62530748398220504506922236409631360682426582631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH4)) = q11EdgeS002G021082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E0AtanDown ^ 2) 3 2 q11EdgeS002G021082E0AtanH4 q11EdgeS002G021082E0AtanH3 q11EdgeS002G021082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ee6aba4376b2574f : q11EdgeS002G021082E0AtanH2 = N3.frac (33084374303992327815597563031605342951977921528537187612356899942315917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanH2_exact : hsum (-q11EdgeS002G021082E0AtanDown ^ 2) 2 4 = q11EdgeS002G021082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge8 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (-416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E0AtanH2 = N3.frac (33084374303992327815597563031605342951977921528537187612356899942315917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ee6aba4376b2574f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E0AtanH3 = N3.frac (62530748398220504506922236409631360682426582631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_02ff84d7f98ed077
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-416690966522856809169 : Int) * (62530748398220504506922236409631360682426582631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-26055997987452082286439911120568407588608080006559536872549576943639 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH3) = N3.frac (-26055997987452082286439911120568407588608080006559536872549576943639) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-26055997987452082286439911120568407588608080006559536872549576943639 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33084374303992327815597563031605342951977921528537187612356899942315917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH3)) = N3.frac (33084374303992327815597563031605342951977921528537187612356899942315917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33084374303992327815597563031605342951977921528537187612356899942315917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33084374303992327815597563031605342951977921528537187612356899942315917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH3)) = q11EdgeS002G021082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E0AtanDown ^ 2) 2 3 q11EdgeS002G021082E0AtanH3 q11EdgeS002G021082E0AtanH2 q11EdgeS002G021082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e90e78e4e00bf8ba : q11EdgeS002G021082E0AtanH1 = N3.frac (12506783734503830698065600534162552958513629818038282874356033602228339788208056942521387107241) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanH1_exact : hsum (-q11EdgeS002G021082E0AtanDown ^ 2) 1 5 = q11EdgeS002G021082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge8 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (-416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E0AtanH1 = N3.frac (12506783734503830698065600534162552958513629818038282874356033602228339788208056942521387107241) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e90e78e4e00bf8ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E0AtanH2 = N3.frac (33084374303992327815597563031605342951977921528537187612356899942315917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ee6aba4376b2574f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-416690966522856809169 : Int) * (33084374303992327815597563031605342951977921528537187612356899942315917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-13785959905534531116008302146405504521138495647961476520863855264883006111365722522780242973 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH2) = N3.frac (-13785959905534531116008302146405504521138495647961476520863855264883006111365722522780242973) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-13785959905534531116008302146405504521138495647961476520863855264883006111365722522780242973 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12506783734503830698065600534162552958513629818038282874356033602228339788208056942521387107241 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH2)) = N3.frac (12506783734503830698065600534162552958513629818038282874356033602228339788208056942521387107241) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12506783734503830698065600534162552958513629818038282874356033602228339788208056942521387107241 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12506783734503830698065600534162552958513629818038282874356033602228339788208056942521387107241 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH2)) = q11EdgeS002G021082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E0AtanDown ^ 2) 1 4 q11EdgeS002G021082E0AtanH2 q11EdgeS002G021082E0AtanH1 q11EdgeS002G021082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_397b8777c86a79e4 : q11EdgeS002G021082E0AtanH0 = N3.frac (946373619499934574118575458414322947201650153945408079235655069062191146752035395215099437366621486478496857858393517) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanH0_exact : hsum (-q11EdgeS002G021082E0AtanDown ^ 2) 0 6 = q11EdgeS002G021082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge8 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (-416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E0AtanH0 = N3.frac (946373619499934574118575458414322947201650153945408079235655069062191146752035395215099437366621486478496857858393517) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_397b8777c86a79e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E0AtanH1 = N3.frac (12506783734503830698065600534162552958513629818038282874356033602228339788208056942521387107241) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e90e78e4e00bf8ba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-416690966522856809169 : Int) * (12506783734503830698065600534162552958513629818038282874356033602228339788208056942521387107241 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1737154600807581926888943995382759983081072250166731211850740977471533374616235122056344391546796128412628158364243 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH1) = N3.frac (-1737154600807581926888943995382759983081072250166731211850740977471533374616235122056344391546796128412628158364243) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1737154600807581926888943995382759983081072250166731211850740977471533374616235122056344391546796128412628158364243 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946373619499934574118575458414322947201650153945408079235655069062191146752035395215099437366621486478496857858393517 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH1)) = N3.frac (946373619499934574118575458414322947201650153945408079235655069062191146752035395215099437366621486478496857858393517) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946373619499934574118575458414322947201650153945408079235655069062191146752035395215099437366621486478496857858393517 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946373619499934574118575458414322947201650153945408079235655069062191146752035395215099437366621486478496857858393517 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082E0AtanDown ^ 2)) * q11EdgeS002G021082E0AtanH1)) = q11EdgeS002G021082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E0AtanDown ^ 2) 0 5 q11EdgeS002G021082E0AtanH1 q11EdgeS002G021082E0AtanH0 q11EdgeS002G021082E0AtanH1_exact hBridge33
theorem q11EdgeS002G021082E0AtanP0_exact : (q11EdgeS002G021082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G021082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_04bfe2022fe473f0 : q11EdgeS002G021082E0AtanP1 = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanP1_exact : (q11EdgeS002G021082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G021082E0AtanP1 = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_04bfe2022fe473f0
  have hBridge2 : q11EdgeS002G021082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge10 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (416690966522856809169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E0AtanP0 * (q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (416690966522856809169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (416690966522856809169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E0AtanP0 * (q11EdgeS002G021082E0AtanDown ^ 2)) = q11EdgeS002G021082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0AtanDown ^ 2) 0 q11EdgeS002G021082E0AtanP0 q11EdgeS002G021082E0AtanP1 q11EdgeS002G021082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ecc4158ae3ed6045 : q11EdgeS002G021082E0AtanP2 = N3.frac (173631361581752574057995777402388082470561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanP2_exact : (q11EdgeS002G021082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G021082E0AtanP2 = N3.frac (173631361581752574057995777402388082470561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ecc4158ae3ed6045
  have hBridge2 : q11EdgeS002G021082E0AtanP1 = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_04bfe2022fe473f0
  have hBridge3 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge10 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (416690966522856809169 : Int) * (416690966522856809169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (173631361581752574057995777402388082470561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E0AtanP1 * (q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (173631361581752574057995777402388082470561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173631361581752574057995777402388082470561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (173631361581752574057995777402388082470561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E0AtanP1 * (q11EdgeS002G021082E0AtanDown ^ 2)) = q11EdgeS002G021082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0AtanDown ^ 2) 1 q11EdgeS002G021082E0AtanP1 q11EdgeS002G021082E0AtanP2 q11EdgeS002G021082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fead08de10eba675 : q11EdgeS002G021082E0AtanP3 = N3.frac (72350619876180107745516844116538098915433957813115946837373809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanP3_exact : (q11EdgeS002G021082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G021082E0AtanP3 = N3.frac (72350619876180107745516844116538098915433957813115946837373809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fead08de10eba675
  have hBridge2 : q11EdgeS002G021082E0AtanP2 = N3.frac (173631361581752574057995777402388082470561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ecc4158ae3ed6045
  have hBridge3 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge10 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173631361581752574057995777402388082470561 : Int) * (416690966522856809169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (72350619876180107745516844116538098915433957813115946837373809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E0AtanP2 * (q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (72350619876180107745516844116538098915433957813115946837373809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72350619876180107745516844116538098915433957813115946837373809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (72350619876180107745516844116538098915433957813115946837373809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E0AtanP2 * (q11EdgeS002G021082E0AtanDown ^ 2)) = q11EdgeS002G021082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0AtanDown ^ 2) 2 q11EdgeS002G021082E0AtanP2 q11EdgeS002G021082E0AtanP3 q11EdgeS002G021082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_25e04e809699fc94 : q11EdgeS002G021082E0AtanP4 = N3.frac (30147849724733303736322256948363236392391609371895630106784698556129000729431654721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanP4_exact : (q11EdgeS002G021082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G021082E0AtanP4 = N3.frac (30147849724733303736322256948363236392391609371895630106784698556129000729431654721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_25e04e809699fc94
  have hBridge2 : q11EdgeS002G021082E0AtanP3 = N3.frac (72350619876180107745516844116538098915433957813115946837373809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fead08de10eba675
  have hBridge3 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge10 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72350619876180107745516844116538098915433957813115946837373809 : Int) * (416690966522856809169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (30147849724733303736322256948363236392391609371895630106784698556129000729431654721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E0AtanP3 * (q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (30147849724733303736322256948363236392391609371895630106784698556129000729431654721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30147849724733303736322256948363236392391609371895630106784698556129000729431654721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (30147849724733303736322256948363236392391609371895630106784698556129000729431654721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E0AtanP3 * (q11EdgeS002G021082E0AtanDown ^ 2)) = q11EdgeS002G021082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0AtanDown ^ 2) 3 q11EdgeS002G021082E0AtanP3 q11EdgeS002G021082E0AtanP4 q11EdgeS002G021082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_657c1c34f302edde : q11EdgeS002G021082E0AtanP5 = N3.frac (12562336640384962936640100706194850086369755736781779065252824617900336759692711606407058980285794936849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanP5_exact : (q11EdgeS002G021082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G021082E0AtanP5 = N3.frac (12562336640384962936640100706194850086369755736781779065252824617900336759692711606407058980285794936849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_657c1c34f302edde
  have hBridge2 : q11EdgeS002G021082E0AtanP4 = N3.frac (30147849724733303736322256948363236392391609371895630106784698556129000729431654721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_25e04e809699fc94
  have hBridge3 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge10 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30147849724733303736322256948363236392391609371895630106784698556129000729431654721 : Int) * (416690966522856809169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (12562336640384962936640100706194850086369755736781779065252824617900336759692711606407058980285794936849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E0AtanP4 * (q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (12562336640384962936640100706194850086369755736781779065252824617900336759692711606407058980285794936849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12562336640384962936640100706194850086369755736781779065252824617900336759692711606407058980285794936849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (12562336640384962936640100706194850086369755736781779065252824617900336759692711606407058980285794936849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E0AtanP4 * (q11EdgeS002G021082E0AtanDown ^ 2)) = q11EdgeS002G021082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0AtanDown ^ 2) 4 q11EdgeS002G021082E0AtanP4 q11EdgeS002G021082E0AtanP5 q11EdgeS002G021082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e47ccf6e0029e88 : q11EdgeS002G021082E0AtanP6 = N3.frac (5234612196467508069441257502461585239686459818883235793138430175178687536101407581056657119185589923303336422511523999168481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanP6_exact : (q11EdgeS002G021082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G021082E0AtanP6 = N3.frac (5234612196467508069441257502461585239686459818883235793138430175178687536101407581056657119185589923303336422511523999168481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8e47ccf6e0029e88
  have hBridge2 : q11EdgeS002G021082E0AtanP5 = N3.frac (12562336640384962936640100706194850086369755736781779065252824617900336759692711606407058980285794936849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_657c1c34f302edde
  have hBridge3 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20413009737 : Int) * (20413009737 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (416690966522856809169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E0AtanDown ^ 2) = (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanDown) := pow_two q11EdgeS002G021082E0AtanDown
  have hBridge10 : (q11EdgeS002G021082E0AtanDown ^ 2) = N3.frac (416690966522856809169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12562336640384962936640100706194850086369755736781779065252824617900336759692711606407058980285794936849 : Int) * (416690966522856809169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5234612196467508069441257502461585239686459818883235793138430175178687536101407581056657119185589923303336422511523999168481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E0AtanP5 * (q11EdgeS002G021082E0AtanDown ^ 2)) = N3.frac (5234612196467508069441257502461585239686459818883235793138430175178687536101407581056657119185589923303336422511523999168481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5234612196467508069441257502461585239686459818883235793138430175178687536101407581056657119185589923303336422511523999168481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5234612196467508069441257502461585239686459818883235793138430175178687536101407581056657119185589923303336422511523999168481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E0AtanP5 * (q11EdgeS002G021082E0AtanDown ^ 2)) = q11EdgeS002G021082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E0AtanDown ^ 2) 5 q11EdgeS002G021082E0AtanP5 q11EdgeS002G021082E0AtanP6 q11EdgeS002G021082E0AtanP5_exact hBridge19
def q11EdgeS002G021082E0AtanSeries : QI := ⟨((18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Rat) / (5005 * 2 ^ 494)), ((18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G021082E0AtanShifted : QI := ⟨((18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Rat) / (5005 * 2 ^ 494)), ((18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G021082E0AtanPositive : QI := ⟨((7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G021082E0AtanValue : QI := ⟨((822803196169 : Rat) / 549755813888), ((411401598085 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f3174d77a63c8c61 : q11EdgeS002G021082E0AtanSeries.lo = N3.frac (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1e26a603ae1529b : q11EdgeS002G021082E0AtanSeries.hi = N3.frac (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanSeries_exact : atser q11EdgeS002G021082E0AtanRatio = q11EdgeS002G021082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082E0AtanRatio q11EdgeS002G021082E0AtanDown q11EdgeS002G021082E0AtanUp q11EdgeS002G021082E0AtanH0 q11EdgeS002G021082E0AtanP6 q11EdgeS002G021082E0AtanSeries
    q11EdgeS002G021082E0AtanDown_exact q11EdgeS002G021082E0AtanUp_exact q11EdgeS002G021082E0AtanH0_exact q11EdgeS002G021082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E0AtanDown = N3.frac (20413009737) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G021082E0AtanUp = N3.frac (81652038949) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082E0AtanH0 = N3.frac (946373619499934574118575458414322947201650153945408079235655069062191146752035395215099437366621486478496857858393517) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_397b8777c86a79e4
  have hBridge7 : q11EdgeS002G021082E0AtanP6 = N3.frac (5234612196467508069441257502461585239686459818883235793138430175178687536101407581056657119185589923303336422511523999168481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8e47ccf6e0029e88
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (20413009737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20413009737 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (20413009737 : Int) * (946373619499934574118575458414322947201650153945408079235655069062191146752035395215099437366621486478496857858393517 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (19318333909692097532345429025180812901489821494955164087875894442339915337204494447094468024388066042278970200587291829698675029 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanH0) = N3.frac (19318333909692097532345429025180812901489821494955164087875894442339915337204494447094468024388066042278970200587291829698675029) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20413009737 : Int) * (5234612196467508069441257502461585239686459818883235793138430175178687536101407581056657119185589923303336422511523999168481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (106854189735910199225630461547272640966175183109922748711401692954817164389318571971515158522605816614480089597314485389735382556499497 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanP6) = N3.frac (106854189735910199225630461547272640966175183109922748711401692954817164389318571971515158522605816614480089597314485389735382556499497) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (106854189735910199225630461547272640966175183109922748711401692954817164389318571971515158522605816614480089597314485389735382556499497 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (106854189735910199225630461547272640966175183109922748711401692954817164389318571971515158522605816614480089597314485389735382556499497 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanP6) / (13 : Rat)) = N3.frac (106854189735910199225630461547272640966175183109922748711401692954817164389318571971515158522605816614480089597314485389735382556499497) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((19318333909692097532345429025180812901489821494955164087875894442339915337204494447094468024388066042278970200587291829698675029 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (106854189735910199225630461547272640966175183109922748711401692954817164389318571971515158522605816614480089597314485389735382556499497 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanH0) - ((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanP6) / (13 : Rat))) = N3.frac (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((19318333909692097532345429025180812901489821494955164087875894442339915337204494447094468024388066042278970200587291829698675029 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (106854189735910199225630461547272640966175183109922748711401692954817164389318571971515158522605816614480089597314485389735382556499497 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18975476532482968312081957422715288372025476637647229764611533424936714286358745453333109907856912768583663702793017304667364479054516037201899163720617 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanH0) + ((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanP6) / (13 : Rat))) = N3.frac (18975476532482968312081957422715288372025476637647229764611533424936714286358745453333109907856912768583663702793017304667364479054516037201899163720617) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81652038949 : Int) * 274877906944 - (20413009737 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G021082E0AtanUp - q11EdgeS002G021082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((18975476532482968312081957422715288372025476637647229764611533424936714286358745453333109907856912768583663702793017304667364479054516037201899163720617 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanH0) + ((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G021082E0AtanUp - q11EdgeS002G021082E0AtanDown)) = N3.frac (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082E0AtanSeries.lo = N3.frac (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3174d77a63c8c61
  have hBridge52 : q11EdgeS002G021082E0AtanSeries.hi = N3.frac (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1e26a603ae1529b
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanH0) - ((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanP6) / (13 : Rat))) = q11EdgeS002G021082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanH0) + ((q11EdgeS002G021082E0AtanDown * q11EdgeS002G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G021082E0AtanUp - q11EdgeS002G021082E0AtanDown)) = q11EdgeS002G021082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7d7a398ae9026eeb : q11EdgeS002G021082E0AtanShifted.lo = N3.frac (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8d68fd8877925a6 : q11EdgeS002G021082E0AtanShifted.hi = N3.frac (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanShifted_exact : atanS q11EdgeS002G021082E0AtanReduced = q11EdgeS002G021082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082E0AtanReduced q11EdgeS002G021082E0AtanRatio q11EdgeS002G021082E0AtanIndex q11EdgeS002G021082E0AtanSeries q11EdgeS002G021082E0AtanShifted
    q11EdgeS002G021082E0AtanIndex_exact q11EdgeS002G021082E0AtanRatio_exact q11EdgeS002G021082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E0AtanSeries.lo = N3.frac (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3174d77a63c8c61
  have hBridge5 : q11EdgeS002G021082E0AtanSeries.hi = N3.frac (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1e26a603ae1529b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082E0AtanSeries.lo) = N3.frac (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082E0AtanSeries.hi) = N3.frac (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082E0AtanShifted.lo = N3.frac (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d7a398ae9026eeb
  have hBridge17 : q11EdgeS002G021082E0AtanShifted.hi = N3.frac (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e8d68fd8877925a6
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082E0AtanSeries.lo) = q11EdgeS002G021082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082E0AtanSeries.hi) = q11EdgeS002G021082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dc7c90c80965ec51 : q11EdgeS002G021082E0AtanPositive.lo = N3.frac (7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_944ad6c2e13832e7 : q11EdgeS002G021082E0AtanPositive.hi = N3.frac (7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E0AtanPositive_exact : atanP q11EdgeS002G021082E0AtanMagnitude = q11EdgeS002G021082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082E0AtanMagnitude q11EdgeS002G021082E0AtanReduced q11EdgeS002G021082E0AtanShifted q11EdgeS002G021082E0AtanPositive
    q11EdgeS002G021082E0AtanReduced_exact q11EdgeS002G021082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E0AtanMagnitude = N3.frac (12027430075132704493921) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (12027430075132704493921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11134247898482704493920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082E0AtanShifted.lo = N3.frac (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d7a398ae9026eeb
  have hBridge24 : q11EdgeS002G021082E0AtanShifted.hi = N3.frac (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e8d68fd8877925a6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (18975476532715789292248326221896047774168162250091388165266895146006081226960287830101593530656758285948296448113440755588283661170185840795577010330537 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082E0AtanShifted.hi) = N3.frac (7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (18975476532482886034355860771861884636570085237713685809720538784420206507055170244116530132556494701911601296314224154998374546900765940957330659107927 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082E0AtanShifted.lo) = N3.frac (7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082E0AtanPositive.lo = N3.frac (7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc7c90c80965ec51
  have hBridge46 : q11EdgeS002G021082E0AtanPositive.hi = N3.frac (7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_944ad6c2e13832e7
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082E0AtanShifted.hi) = q11EdgeS002G021082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082E0AtanShifted.lo) = q11EdgeS002G021082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082E0AtanValue_exact : atanI q11EdgeS002G021082E0AtanArgument = q11EdgeS002G021082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082E0AtanArgument q11EdgeS002G021082E0AtanMagnitude q11EdgeS002G021082E0AtanPositive q11EdgeS002G021082E0AtanValue
    q11EdgeS002G021082E0AtanMagnitude_exact q11EdgeS002G021082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E0AtanArgument = N3.frac (12027430075132704493921) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (12027430075132704493921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027430075132704493921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082E0AtanPositive.lo = N3.frac (7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc7c90c80965ec51
  have hBridge10 : q11EdgeS002G021082E0AtanPositive.hi = N3.frac (7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_944ad6c2e13832e7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1645606392338 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1010467860962385220929570352595280150790822112029453370489449432480739180223431920085739065249491670239445557631721896769768280002846846230170080045709442032894738432 rfl
  have hInt13 : (7307657112736194486995360929927622644483164505271998577504823329138314351608948268358824703539099320509716852037946021188743934557282060708363366187802954827244056507 : Int) * 1099511627776 < ((1645606392338 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3872141981016221378465709064628094024294094670482478070151200749683318805024357745133677199073251240902721251825353149352643319458039987506699398354290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G021082E0AtanPositive.lo) = N3.frac (1645606392338) 1099511627776 := root129_rdn_cert (1645606392338 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1645606392340 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1012193376783207131979823252119928048733241780118735666800174198503822762144090597601203606381334213887726334013381418820126572206955405474807701878469607343075098623 rfl
  have hInt17 : (7307657112740636764124961689900191213399293677404992400657361948878241309225380843343151604299465000403896650335710565070891938905421544746315022864127507709307310149 : Int) * 1099511627776 ≤ (1645606392340 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3870416465195399467415456165103446126351675002393195773840475983660235223103699067618212657941408697254440475443693627302285027253931428262061776521530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G021082E0AtanPositive.hi) = N3.frac (1645606392340) 1099511627776 := root129_rup_cert (1645606392340 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082E0AtanValue.lo = N3.frac (822803196169) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G021082E0AtanValue.hi = N3.frac (411401598085) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645606392338 : Int) * 549755813888 = (822803196169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082E0AtanPositive.lo) = q11EdgeS002G021082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645606392340 : Int) * 274877906944 = (411401598085 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082E0AtanPositive.hi) = q11EdgeS002G021082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082E0 : EV := ⟨⟨((-37905530699 : Rat) / 1099511627776), ((-9476382591 : Rat) / 274877906944)⟩, ⟨((961451606559 : Rat) / 1099511627776), ((1922903213397 : Rat) / 2199023255552)⟩, ⟨((822803196169 : Rat) / 549755813888), ((411401598085 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G021082E0AtU_exact : edge q11EdgeS002G021082E0U q11EdgeS002G021082Y = q11EdgeS002G021082E0 := by
  refine q11Edge082_exact q11EdgeS002G021082E0U q11EdgeS002G021082Y q11EdgeS002G021082E0LogArgument q11EdgeS002G021082E0AtanArgument q11EdgeS002G021082E0LogValue q11EdgeS002G021082E0AtanValue q11EdgeS002G021082E0
    q11EdgeS002G021082E0LogArgument_exact q11EdgeS002G021082E0AtanArgument_exact q11EdgeS002G021082E0LogValue_exact q11EdgeS002G021082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E0U = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (5030425598317546645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5030425598317546644999 rfl
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (12027430075132704493921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027430075132704493921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082E0LogValue.lo = N3.frac (961451606559) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G021082E0LogValue.hi = N3.frac (1922903213397) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (961451606559 : Int) * (1099511627776 : Int) = (961451606559 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.lo) = N3.frac (961451606559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1922903213397 : Int) * (2199023255552 : Int) = (1922903213397 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.hi) = N3.frac (1922903213397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082E0AtanValue.lo = N3.frac (822803196169) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G021082E0AtanValue.hi = N3.frac (411401598085) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((961451606559 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-138060021217 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.lo) - (1 : Rat)) = N3.frac (-138060021217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12027430075132704493921 : Int) * (-138060021217 : Int) * (5531011438012184438586757611520000 : Int) = (-1660507251358805086521324507521857 : Int) * 5030425598317546645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1660507251358805086521324507521857) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (822803196169 : Int) * (4321102685947019092645904384 : Int) = (1148301796420006814459140625 : Int) * 1006085119663509329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082E0AtanValue.lo) = N3.frac (1148301796420006814459140625) (4321102685947019092645904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1660507251358805086521324507521857 : Int) * 4321102685947019092645904384 + (1148301796420006814459140625 : Int) * 5531011438012184438586757611520000) * (5531011438012184438586757611520000 : Int) = (-190680951941196364013624507521857 : Int) * 5531011438012184438586757611520000 * 4321102685947019092645904384 := rfl
  have hBridge57 : ((q11EdgeS002G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E0AtanValue.lo)) = N3.frac (-190680951941196364013624507521857) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1922903213397 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-276120042155 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.hi) - (1 : Rat)) = N3.frac (-276120042155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2212404575204873775434703044608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12027430075132704493921 : Int) * (-276120042155 : Int) * (2212404575204873775434703044608000 : Int) = (-664202899872391436416124892247951 : Int) * 5030425598317546645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.hi) - (1 : Rat))) = N3.frac (-664202899872391436416124892247951) (2212404575204873775434703044608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (411401598085 : Int) * (2160551342973509546322952192 : Int) = (574150898210701205805078125 : Int) * 1006085119663509329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082E0AtanValue.hi) = N3.frac (574150898210701205805078125) (2160551342973509546322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2212404575204873775434703044608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2212404575204873775434703044608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-664202899872391436416124892247951 : Int) * 2160551342973509546322952192 + (574150898210701205805078125 : Int) * 2212404575204873775434703044608000) * (2212404575204873775434703044608000 : Int) = (-76272380104633401671724892247951 : Int) * 2212404575204873775434703044608000 * 2160551342973509546322952192 := rfl
  have hBridge77 : ((q11EdgeS002G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E0AtanValue.hi)) = N3.frac (-76272380104633401671724892247951) (2212404575204873775434703044608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531011438012184438586757611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-37905530699 : Int) * 5531011438012184438586757611520000 ≤ (-190680951941196364013624507521857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5348951543427509911339930084179968 rfl
  have hInt80 : (-190680951941196364013624507521857 : Int) * 1099511627776 < ((-37905530699 : Int)+1) * 5531011438012184438586757611520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182059894584674527246827527340031 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E0AtanValue.lo))) = N3.frac (-37905530699) 1099511627776 := root129_rdn_cert (-37905530699 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2212404575204873775434703044608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-37905530364 : Int)-1) * 2212404575204873775434703044608000 < (-76272380104633401671724892247951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1898000318914051462943685711233023 rfl
  have hInt84 : (-76272380104633401671724892247951 : Int) * 1099511627776 ≤ (-37905530364 : Int) * 2212404575204873775434703044608000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314404256290822312491017333374976 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E0AtanValue.hi))) = N3.frac (-37905530364) 1099511627776 := root129_rup_cert (-37905530364 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082E0.g.lo = N3.frac (-37905530699) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-37905530699 : Int) * 1099511627776 = (-37905530699 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E0AtanValue.lo))) = q11EdgeS002G021082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082E0.g.hi = N3.frac (-9476382591) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-37905530364 : Int) * 274877906944 = (-9476382591 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E0AtanValue.hi))) = q11EdgeS002G021082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082E0.l.lo = N3.frac (961451606559) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (961451606559 : Int) * 1099511627776 = (961451606559 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.lo) = q11EdgeS002G021082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082E0.l.hi = N3.frac (1922903213397) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1922903213397 : Int) * 2199023255552 = (1922903213397 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E0LogValue.hi) = q11EdgeS002G021082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082E0.a.lo = N3.frac (822803196169) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (822803196169 : Int) * 549755813888 = (822803196169 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G021082E0AtanValue.lo = q11EdgeS002G021082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082E0.a.hi = N3.frac (411401598085) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (411401598085 : Int) * 274877906944 = (411401598085 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G021082E0AtanValue.hi = q11EdgeS002G021082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082E0_exact : edge (q11EdgeS002G021082X) q11EdgeS002G021082Y = q11EdgeS002G021082E0 := by
  rw [q11EdgeS002G021082E0U_exact]
  exact q11EdgeS002G021082E0AtU_exact

end Li2Lean.P0.Q11Data
end
